-- Prove2me | Theorems.hex_be.hex_7b.Thm_BitcoinSig_checkSig_empty
-- name    : BitcoinSig.checkSig_empty
-- status  : Proved
-- author  : @pitimespi
-- created : 2026-10-26T14:20:31.36354+00:00
-- url     : https://prove2.me/theorems/be7bc6ef-e304-424c-9d38-59d0728eefe0
-- title:
--   An empty signature is a clean failure
-- statement:
--   With the public-key encoding check passing, `checkSigPreTapscript … [] pk = some false`: an empty signature passes `CheckSignatureEncoding` and makes `CheckECDSASignature` return `false` — a script-level `false`, not a script error.
-- source:
--   Bitcoin Core a773e1e33b349dc819b5a0edc1c7a4839dc73b48: IsValidSignatureEncoding, IsLowDERSignature, IsCompressedOrUncompressedPubKey, IsCompressedPubKey, IsDefinedHashtypeSignature, CheckSignatureEncoding, CheckPubKeyEncoding, FindAndDelete, CTransactionSignatureSerializer, SignatureHash (BASE and WITNESS_V0), EvalChecksigPreTapscript, GenericTransactionSignatureChecker::CheckECDSASignature/CheckLockTime/CheckSequence, src/script/interpreter.cpp: https://github.com/bitcoin/bitcoin/blob/a773e1e33b349dc819b5a0edc1c7a4839dc73b48/src/script/interpreter.cpp; GetScriptOp, src/script/script.cpp; CPubKey::IsValid/Verify/CheckLowS and ecdsa_signature_parse_der_lax, src/pubkey.cpp and pubkey.h; secp256k1_eckey_pubkey_parse (src/secp256k1/src/eckey_impl.h), secp256k1_ecdsa_sig_verify (ecdsa_impl.h), secp256k1_schnorrsig_verify (modules/schnorrsig/main_impl.h); BIP66, BIP143, BIP340 at bips revision 100ba872c808946155b1eeb8c4568058f2eea0a7

import Definitions.hex_5b.hex_61.Def_BitcoinSig
open BitcoinSig BitcoinSer

theorem BitcoinSig.checkSig_empty (f : SigFlags) (tx : Tx) (nIn : Nat) (amount : Int) (v : SigVersion)
    (scriptCode pk : Bytes) (hpk : BitcoinSig.checkPubKeyEncoding f v pk = true) :
    BitcoinSig.checkSigPreTapscript f tx nIn amount v scriptCode [] pk = some false := by sorry
