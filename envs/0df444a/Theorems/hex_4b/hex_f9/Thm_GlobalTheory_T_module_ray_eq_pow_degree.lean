-- Prove2me | Theorems.hex_4b.hex_f9.Thm_GlobalTheory_T_module_ray_eq_pow_degree
-- name    : GlobalTheory.T.module_ray_eq_pow_degree
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T22:49:08.804886+00:00
-- url     : https://prove2.me/theorems/4bf9ba85-cc3f-5239-a35a-62b2bdb7aff7
-- title:
--   T: module ray eq pow degree
-- statement:
--   The T construction uses the module ray eq pow degree property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ModuleRayEqPowDegreeStatement.lean#L9-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ModuleRayEqPowDegreeStatement.lean#L9-L11

import Mathlib
import Definitions.hex_1b.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ModuleRayEqPowDegree
import Definitions.hex_eb.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThPr
import Definitions.hex_e0.hex_56.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PureAdelicFunctionFormulaStatement
import Definitions.hex_4c.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BoundedDenominatorsCompactIdeleSetStatement
import Definitions.hex_c9.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ModuleRayEqPowDegreeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology Filter GroundTheory.Global PositivityTheory.Rg.Base1 GlobalTheory.CompanionTheory.BasePsi
open scoped ENNReal NNReal Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.module_ray_eq_pow_degree : ∀ (F : Type) [Field F] [NumberField F], IsTotallyReal F → ∀ (θ : ℝ →+* Ainf F) (r : ℝ → (AF F)ˣ), IsRay θ r →
    ∀ δ : ℝ, 0 < δ → md (r δ) = δ ^ Module.finrank ℚ F := by sorry
