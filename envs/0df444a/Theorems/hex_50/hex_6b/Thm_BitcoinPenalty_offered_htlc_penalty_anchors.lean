-- Prove2me | Theorems.hex_50.hex_6b.Thm_BitcoinPenalty_offered_htlc_penalty_anchors
-- name    : BitcoinPenalty.offered_htlc_penalty_anchors
-- status  : Proved
-- author  : @pitimespi
-- created : 2026-10-29T22:52:01.294852+00:00
-- url     : https://prove2.me/theorems/506b75b3-1be3-4934-b152-7629661d8e76
-- title:
--   Offered HTLC penalty, anchors form
-- statement:
--   As `offered_htlc_penalty` for the anchors-form script (the revocation path skips the one-block delay).
-- source:
--   BOLT #3 (commitment transaction outputs, revocation) and BOLT #5 (penalty transactions): https://github.com/lightning/bolts/blob/master/03-transactions.md, https://github.com/lightning/bolts/blob/master/05-onchain.md#revoked-transaction-close-handling; Bitcoin Core a773e1e33b349dc819b5a0edc1c7a4839dc73b48: VerifyScript, EvalScript, CheckSequence, IsFinalTx (src/script/interpreter.cpp, src/consensus/tx_verify.cpp); BIP68, BIP112, BIP141

import Definitions.hex_3d.hex_fa.Def_BitcoinPenalty
import Definitions.hex_4d.hex_bd.Def_BitcoinVerify
import Definitions.hex_a2.hex_e9.Def_BitcoinScript
import Definitions.hex_0e.hex_d7.Def_BitcoinSer
open BitcoinPenalty BitcoinToLocal BitcoinHtlc BitcoinAnchors BitcoinScript BitcoinSig BitcoinVerify

theorem BitcoinPenalty.offered_htlc_penalty_anchors (tap : BitcoinVerify.TaprootHandler) (c : BitcoinVerify.Ctx)
    (hf : c.flags.witness = true) (K : BitcoinPenalty.CommitmentKeys) (hK : BitcoinPenalty.WellFormed K)
    (h : BitcoinPenalty.Htlc) (hw : BitcoinPenalty.HtlcWellFormed h)
    (hh : BitcoinScript.castToBool (BitcoinSer.sha256 (BitcoinPenalty.offeredBytesAnchors K h)) = true)
    (hR : BitcoinPenalty.HoldsRevocation (BitcoinPenalty.oracleOf c (BitcoinPenalty.offeredBytesAnchors K h)) K) :
    ∃ sigR, BitcoinVerify.verifyScript tap c [] (BitcoinPenalty.p2wshOf (BitcoinPenalty.offeredBytesAnchors K h))
      (BitcoinPenalty.htlcPenaltyWitness K sigR (BitcoinPenalty.offeredBytesAnchors K h)) = true := by sorry
