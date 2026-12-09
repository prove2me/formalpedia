-- Prove2me | Theorems.hex_57.hex_46.Thm_PPSLattice_FiniteCoins_finiteSmudging_properties
-- name    : PPSLattice.FiniteCoins.finiteSmudging_properties
-- status  : Proved
-- author  : @studer
-- created : 2026-12-08T23:21:29.852581+00:00
-- url     : https://prove2.me/theorems/5746d113-63c8-5c55-abad-76a64813a6dd
-- title:
--   Polynomial-time finite-coin smudging with exact radius and statistical guarantee
-- statement:
--   The paper’s real floor for the smudging radius has a binary polynomial-time implementation. The finite-coin law always stays inside the intended interval and changes any Boolean acceptance probability by at most 2^(-λ).
-- source:
--   The smudging draw in Construction 4.6 of Goyal–Yadugiri, New Results in Adaptively-Secure Broadcast Encryption and Succinct Computational Secret Sharing from Standard Lattices.

import Definitions.hex_61.hex_0e.Def_PPSLattice_PPTSampler
import Definitions.hex_df.hex_91.Def_PPSLattice_Params_Valid
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime
import Definitions.hex_87.hex_cb.Def_PPSLattice_encBin
import Definitions.hex_c3.hex_f7.Def_AvoidPlast_fixedBits
import Theorems.hex_ce.hex_7b.Thm_PPADSIS_SubexpSIS_Sim_poly_of_polyTimeComputable
import Theorems.hex_1d.hex_08.Thm_PPSLattice_PolyTimeOn_outputLength_le_pow_of_inputLength_le_pow
import Theorems.hex_35.hex_c5.Thm_PPSLattice_polyTimeComputable_encNat_padded_length_pow
import Definitions.hex_57.hex_5e.Def_PPSLattice_FiniteSmudging
import Theorems.hex_5b.hex_94.Thm_PPSLattice_FiniteCoins_pmf_acceptance_coins_modulo_le
import Definitions.hex_4e.hex_1d.Def_PPSLattice_unifInt
import Definitions.hex_da.hex_69.Def_PPSLattice_iidVec
open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
set_option autoImplicit false

namespace PPSLattice.FiniteCoins

theorem finiteSmudging_properties :
    PPTSampler (fun a : ℕ × ℕ × ℕ => BeyondDS.tup [encNat a.1,encBin a.2.1,encBin a.2.2])
      (fun a => (finiteSmudging a.2.1 a.2.2 a.1).map signedBits) ∧
    ∀ m chi lam : ℕ,
      smudgeRadius m chi = ⌊Real.sqrt m * (chi : ℝ)⌋₊ ∧
      (∀ z ∈ (finiteSmudging m chi lam).support, |z| ≤ (smudgeRadius m chi : ℤ)) ∧
      ∀ test : ℤ → Bool,
        |(((finiteSmudging m chi lam).map test) true).toReal -
          (((unifInt ⌊Real.sqrt m * (chi : ℝ)⌋₊).map test) true).toReal|
          ≤ (1 : ℝ)/(2^lam : ℕ) := by sorry

end PPSLattice.FiniteCoins
