-- Prove2me | Theorems.hex_98.hex_ac.Thm_GlobalTheory_finite_cechHomology_of_finite_cubeHomology
-- name    : GlobalTheory.finite_cechHomology_of_finite_cubeHomology
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-24T23:51:46.516864+00:00
-- url     : https://prove2.me/theorems/98ac7cbf-b7f6-4216-8860-7ea9724336ac
-- title:
--   Global Theory: finite cech Homology of finite cube Homology
-- statement:
--   The Global Theory construction uses the finite cech Homology of finite cube Homology property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/FiniteCechHomologyOfFiniteCubeHomology.lean#L20-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/FiniteCechHomologyOfFiniteCubeHomology.lean#L20-L34

import Mathlib
import Definitions.hex_57.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_ExistsAwayFracOfMemHomLoc
import Definitions.hex_da.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CubeComplexAcyclicIffQuasiIsoCechAug
import Definitions.hex_de.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_FiniteCechHomologyOfFiniteCubeHomology
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits DirectSum MvPolynomial TensorProduct GlobalTheory
open GlobalTheory

theorem GlobalTheory.finite_cechHomology_of_finite_cubeHomology (ι : Type) [LinearOrder ι] (R : Type)
    [CommRing R] [IsNoetherianRing R] (A : Cube.{0} ι R) (h₀ : Module.Finite R (A.obj ∅))
    (h : ∀ p, Module.Finite R ((cubeComplex A).homology p)) (p : ℕ) :
    Module.Finite R ((cechComplex A).homology p) := by sorry
