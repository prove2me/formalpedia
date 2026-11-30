-- Prove2me | Theorems.hex_4f.hex_90.Thm_BitcoinSig_sigHash_single_bug
-- name    : BitcoinSig.sigHash_single_bug
-- status  : Proved
-- author  : @pitimespi
-- created : 2026-10-26T14:19:05.736863+00:00
-- url     : https://prove2.me/theorems/4f90d370-111e-4b71-9e6d-f409367d761d
-- title:
--   The SIGHASH_SINGLE bug returns the hash 1
-- statement:
--   For every script code, transaction, input index $nIn$ and hash type with $(\text{hashType} \,\&\, \mathtt{0x1f}) = \mathtt{SIGHASH\_SINGLE}$ and $|\mathrm{vout}| \le nIn$: the legacy signature hash is `uint256::ONE` — the historical quirk by which such a signature commits to nothing.
-- source:
--   Bitcoin Core a773e1e33b349dc819b5a0edc1c7a4839dc73b48: IsValidSignatureEncoding, IsLowDERSignature, IsCompressedOrUncompressedPubKey, IsCompressedPubKey, IsDefinedHashtypeSignature, CheckSignatureEncoding, CheckPubKeyEncoding, FindAndDelete, CTransactionSignatureSerializer, SignatureHash (BASE and WITNESS_V0), EvalChecksigPreTapscript, GenericTransactionSignatureChecker::CheckECDSASignature/CheckLockTime/CheckSequence, src/script/interpreter.cpp: https://github.com/bitcoin/bitcoin/blob/a773e1e33b349dc819b5a0edc1c7a4839dc73b48/src/script/interpreter.cpp; GetScriptOp, src/script/script.cpp; CPubKey::IsValid/Verify/CheckLowS and ecdsa_signature_parse_der_lax, src/pubkey.cpp and pubkey.h; secp256k1_eckey_pubkey_parse (src/secp256k1/src/eckey_impl.h), secp256k1_ecdsa_sig_verify (ecdsa_impl.h), secp256k1_schnorrsig_verify (modules/schnorrsig/main_impl.h); BIP66, BIP143, BIP340 at bips revision 100ba872c808946155b1eeb8c4568058f2eea0a7

import Definitions.hex_5b.hex_61.Def_BitcoinSig
open BitcoinSig BitcoinSer

theorem BitcoinSig.sigHash_single_bug (scriptCode : Bytes) (tx : Tx) (nIn hashType : Nat)
    (h1 : hashType &&& 0x1f = BitcoinSig.SIGHASH_SINGLE) (h2 : tx.vout.length ≤ nIn) :
    BitcoinSig.sigHashLegacy scriptCode tx nIn hashType = BitcoinSig.uint256One := by sorry
