-- Prove2me | Theorems.hex_61.hex_b1.Thm_AesGcmDebian_gcmAE_gcmAD_eq_iom_gcmEnc_gcmDec
-- name    : AesGcmDebian.gcmAE_gcmAD_eq_iom_gcmEnc_gcmDec
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-28T19:56:23.870436+00:00
-- url     : https://prove2.me/theorems/61b1cc02-358d-5c3c-8422-6146ffb7cbb3
-- title:
--   SP 800-38D §7 — GCM-AE and GCM-AD with AES are Iwata–Ohashi–Minematsu's GCM encryption and decryption with E = AES_K
-- statement:
--   For every AES key `key` of 16, 24 or 32 bytes, every IV `iv`, every AAD $A$ and every tag length $t \le 16$ bytes (bundles `AesGcmDebian_IomBridge`, `AesGcmDebian_Ref`, `IOM_GCM`):
--   - for every plaintext $P$ with `LengthsOk iv P A`, `IOM.gcmEnc (8t) (aesBlock key)` applied to the bit strings of `iv`, $A$ and $P$ is the pair of bit strings of the ciphertext and the tag of `Sp80038D.gcmAE key iv P A t`;
--   - for every ciphertext $C$ and tag $T$ with `LengthsOk iv C A`, `IOM.gcmDec (8t) (aesBlock key)` applied to the bit strings of `iv`, $A$, $C$ and $T$ is `Sp80038D.gcmAD key iv C A T t` with its plaintext, if any, as a bit string (`none` is FAIL, $\bot$);
--   - for every $C$ and $T$ without `LengthsOk iv C A`, that `IOM.gcmDec` is `none`: Algorithm 5's Step 1, FAIL on unsupported lengths.
--
--   `bitsOfBytes` lists each byte's bits, most significant first; `aesBlock key` is AES under `key` as a function on 128-bit blocks, bytes big-endian. `LengthsOk` is SP 800-38D's length requirements (§5.2.1.1) in bytes; they coincide with the domain `IOM.gcmDec` checks ($1 \le |N| \le 2^{64} - 1$, $|A| \le 2^{64} - 1$, $|C| \le 128(2^{32} - 2)$ bits).
-- source:
--   M. Dworkin, Recommendation for Block Cipher Modes of Operation: Galois/Counter Mode (GCM) and GMAC, NIST SP 800-38D, November 2007 (https://doi.org/10.6028/NIST.SP.800-38D), §7.1–7.2, Algorithms 4 and 5 (pp. 15–17), and T. Iwata, K. Ohashi, K. Minematsu, Breaking and Repairing GCM Security Proofs, CRYPTO 2012, Fig. 1 (https://doi.org/10.1007/978-3-642-32009-5_3)

import Definitions.hex_42.hex_bb.Def_AesGcmDebian_IomBridge

namespace AesGcmDebian

theorem gcmAE_gcmAD_eq_iom_gcmEnc_gcmDec (key iv A : List (BitVec 8)) (t : Nat)
    (hk : Fips197.KeyLenOk key.length) (ht : t ≤ 16) :
    (∀ P : List (BitVec 8), Sp80038D.LengthsOk iv P A →
      IOM.gcmEnc (8 * t) (aesBlock key) (bitsOfBytes iv) (bitsOfBytes A) (bitsOfBytes P) =
        (bitsOfBytes (Sp80038D.gcmAE key iv P A t).1, bitsOfBytes (Sp80038D.gcmAE key iv P A t).2)) ∧
    (∀ C T : List (BitVec 8), Sp80038D.LengthsOk iv C A →
      IOM.gcmDec (8 * t) (aesBlock key) (bitsOfBytes iv) (bitsOfBytes A) (bitsOfBytes C)
          (bitsOfBytes T) =
        (Sp80038D.gcmAD key iv C A T t).map bitsOfBytes) ∧
    (∀ C T : List (BitVec 8), ¬ Sp80038D.LengthsOk iv C A →
      IOM.gcmDec (8 * t) (aesBlock key) (bitsOfBytes iv) (bitsOfBytes A) (bitsOfBytes C)
          (bitsOfBytes T) = none) := by
  sorry

end AesGcmDebian
