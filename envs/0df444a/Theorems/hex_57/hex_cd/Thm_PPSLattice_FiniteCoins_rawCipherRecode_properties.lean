-- Prove2me | Theorems.hex_57.hex_cd.Thm_PPSLattice_FiniteCoins_rawCipherRecode_properties
-- name    : PPSLattice.FiniteCoins.rawCipherRecode_properties
-- status  : Proved
-- author  : @studer
-- created : 2026-12-08T22:39:21.590914+00:00
-- url     : https://prove2.me/theorems/57cdabc9-796c-5354-aae7-45d31c13100e
-- title:
--   Raw PPS ciphertexts preserve efficiency, correctness, compactness and security
-- statement:
--   Replacing framed ciphertexts by raw concatenation preserves efficiency, full compactness, mode indistinguishability, and payload hiding. It preserves correctness when each secret ciphertext has the specified nonce width. Independent uniformly sampled public-key fields become uniform raw ciphertext words. All statements use the mission’s exact PPS definitions.
-- source:
--   Remark 4.7 and Construction 4.6 of Goyal–Yadugiri, New Results in Adaptively-Secure Broadcast Encryption and Succinct Computational Secret Sharing from Standard Lattices.

import Definitions.hex_40.hex_b3.Def_PPSLattice_RawCipherRecode
import Definitions.hex_da.hex_6e.Def_PPSLattice_PPS_Efficient
import Definitions.hex_40.hex_84.Def_PPSLattice_PPS_FullyCompact
import Definitions.hex_47.hex_eb.Def_PPSLattice_PPS_Correct
import Definitions.hex_85.hex_b3.Def_PPSLattice_PPS_ModeInd
import Definitions.hex_b7.hex_31.Def_PPSLattice_PPS_PayloadHiding
import Definitions.hex_b0.hex_25.Def_PPSLattice_PPS_PkUniform
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime
import Theorems.hex_ce.hex_7b.Thm_PPADSIS_SubexpSIS_Sim_poly_of_polyTimeComputable
open QAlgorithms.Complexity
set_option autoImplicit false

namespace PPSLattice.FiniteCoins

theorem rawCipherRecode_properties (E : PPS) :
    (E.Efficient → (rawCipherRecode E).Efficient) ∧
    (E.FullyCompact → (rawCipherRecode E).FullyCompact) ∧
    ((∀ lam N crs msk i mu, ∀ ct ∈ (E.skEnc lam N crs msk i mu).support,
        ∃ t T : Str, t.length = lam ∧ ct = BeyondDS.tup [t,T]) →
      E.Correct → (rawCipherRecode E).Correct) ∧
    ((∃ L : ℕ → ℕ → ℕ, ∀ lam N, 1 ≤ lam → 1 ≤ N →
        ∀ crs ∈ (E.gsetup lam N).support, ∀ i ∈ Finset.Icc 1 N,
          E.pkEnc lam N crs i = (AvgPHETH.uniformDist lam).bind
            (fun t => (AvgPHETH.uniformDist (L lam N)).map (fun T => BeyondDS.tup [t,T]))) →
      (rawCipherRecode E).PkUniform) ∧
    (E.ModeInd → (rawCipherRecode E).ModeInd) ∧
    (E.PayloadHiding → (rawCipherRecode E).PayloadHiding) := by sorry

end PPSLattice.FiniteCoins
