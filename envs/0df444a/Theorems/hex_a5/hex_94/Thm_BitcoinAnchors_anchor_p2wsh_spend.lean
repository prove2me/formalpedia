-- Prove2me | Theorems.hex_a5.hex_94.Thm_BitcoinAnchors_anchor_p2wsh_spend
-- name    : BitcoinAnchors.anchor_p2wsh_spend
-- status  : Proved
-- author  : @pitimespi
-- created : 2026-10-29T20:16:39.722083+00:00
-- url     : https://prove2.me/theorems/a5944448-5c5a-4282-80db-63c1fa8b9c17
-- title:
--   The anchor output under VerifyScript
-- statement:
--   As above with `AnchorSpend`: the anchor is spent by the funding-key holder at any time, or by anyone with a clean-false signature after the delay.
-- source:
--   BOLT #3 with option_anchors: to_remote Output, Anchor Outputs, Offered/Received HTLC Outputs: https://github.com/lightning/bolts/blob/master/03-transactions.md#to_remote-output; Bitcoin Core a773e1e33b349dc819b5a0edc1c7a4839dc73b48: EvalScript (OP_CHECKSIGVERIFY, OP_IFDUP, OP_NOTIF, OP_CHECKSEQUENCEVERIFY, OP_CHECKMULTISIG), GenericTransactionSignatureChecker::CheckSequence (src/script/interpreter.cpp: https://github.com/bitcoin/bitcoin/blob/a773e1e33b349dc819b5a0edc1c7a4839dc73b48/src/script/interpreter.cpp); BIP68, BIP112, BIP141

import Definitions.hex_90.hex_ad.Def_BitcoinAnchors
import Definitions.hex_4d.hex_bd.Def_BitcoinVerify
import Definitions.hex_a2.hex_e9.Def_BitcoinScript
import Definitions.hex_0e.hex_d7.Def_BitcoinSer
import Definitions.hex_5b.hex_61.Def_BitcoinSig
open BitcoinToLocal BitcoinSig BitcoinVerify
open BitcoinScript

theorem BitcoinAnchors.anchor_p2wsh_spend (tap : BitcoinVerify.TaprootHandler) (c : BitcoinVerify.Ctx)
    (hf : c.flags.witness = true) (fundingKey : Bytes) (ws : List Bytes)
    (hfk : fundingKey.length ≤ BitcoinScript.MAX_SCRIPT_ELEMENT_SIZE) :
    BitcoinVerify.verifyScript tap c []
        (BitcoinVerify.witnessBytes 0 (BitcoinSer.sha256 (BitcoinAnchors.anchorBytes fundingKey)))
        (ws ++ [BitcoinAnchors.anchorBytes fundingKey]) = true ↔
      BitcoinScript.castToBool (BitcoinSer.sha256 (BitcoinAnchors.anchorBytes fundingKey)) = true ∧
      (∀ e ∈ ws, e.length ≤ BitcoinScript.MAX_SCRIPT_ELEMENT_SIZE) ∧
      BitcoinAnchors.AnchorSpend (BitcoinVerify.scriptFlagsOf c.flags)
        (BitcoinSig.legacyOracle (BitcoinVerify.sigFlagsOf c.flags) c.tx c.nIn c.amount .witnessV0
          (BitcoinAnchors.anchorBytes fundingKey))
        fundingKey ws.reverse := by sorry
