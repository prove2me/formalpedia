-- Prove2me | Theorems.hex_a9.hex_ca.Thm_BitcoinSig_pubkeyValid_iff
-- name    : BitcoinSig.pubkeyValid_iff
-- status  : Proved
-- author  : @pitimespi
-- created : 2026-10-26T14:19:53.622239+00:00
-- url     : https://prove2.me/theorems/a9ca8ebf-b67a-4a4d-9a3d-821fdef9900e
-- title:
--   CPubKey::IsValid characterized
-- statement:
--   A byte string is a valid `CPubKey` iff it has 33 bytes with header `02`/`03`, or 65 bytes with header `04`/`06`/`07`.
-- source:
--   Bitcoin Core a773e1e33b349dc819b5a0edc1c7a4839dc73b48: IsValidSignatureEncoding, IsLowDERSignature, IsCompressedOrUncompressedPubKey, IsCompressedPubKey, IsDefinedHashtypeSignature, CheckSignatureEncoding, CheckPubKeyEncoding, FindAndDelete, CTransactionSignatureSerializer, SignatureHash (BASE and WITNESS_V0), EvalChecksigPreTapscript, GenericTransactionSignatureChecker::CheckECDSASignature/CheckLockTime/CheckSequence, src/script/interpreter.cpp: https://github.com/bitcoin/bitcoin/blob/a773e1e33b349dc819b5a0edc1c7a4839dc73b48/src/script/interpreter.cpp; GetScriptOp, src/script/script.cpp; CPubKey::IsValid/Verify/CheckLowS and ecdsa_signature_parse_der_lax, src/pubkey.cpp and pubkey.h; secp256k1_eckey_pubkey_parse (src/secp256k1/src/eckey_impl.h), secp256k1_ecdsa_sig_verify (ecdsa_impl.h), secp256k1_schnorrsig_verify (modules/schnorrsig/main_impl.h); BIP66, BIP143, BIP340 at bips revision 100ba872c808946155b1eeb8c4568058f2eea0a7

import Definitions.hex_5b.hex_61.Def_BitcoinSig
open BitcoinSig BitcoinSer

theorem BitcoinSig.pubkeyValid_iff (pk : Bytes) :
    BitcoinSig.pubkeyValid pk = true ↔
      (pk.length = 33 ∧ ((pk.getD 0 0).toNat = 2 ∨ (pk.getD 0 0).toNat = 3)) ∨
      (pk.length = 65 ∧ ((pk.getD 0 0).toNat = 4 ∨ (pk.getD 0 0).toNat = 6 ∨ (pk.getD 0 0).toNat = 7)) := by sorry
