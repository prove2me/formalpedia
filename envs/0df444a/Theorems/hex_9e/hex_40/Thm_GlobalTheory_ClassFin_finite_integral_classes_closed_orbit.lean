-- Prove2me | Theorems.hex_9e.hex_40.Thm_GlobalTheory_ClassFin_finite_integral_classes_closed_orbit
-- name    : GlobalTheory.ClassFin.finite_integral_classes_closed_orbit
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:24:31.642293+00:00
-- url     : https://prove2.me/theorems/9e40a01f-7c8e-59b6-9809-62f8382a10fc
-- title:
--   Class Fin: finite integral classes closed orbit
-- statement:
--   The Class Fin construction uses the finite integral classes closed orbit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/FiniteIntegralClassesClosedOrbit.lean#L43-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/FiniteIntegralClassesClosedOrbit.lean#L43-L126

import Mathlib
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_ff.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsMinNormTensorOfIsClosedTensorSLOrbitStatement
import Definitions.hex_41.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MinNormTensorStabilizerConjTransposeInvariantStatement
import Definitions.hex_cb.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsRealTranslateIsMinNormTensorInOrbitStatement
import Definitions.hex_cd.hex_29.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_TensorSLOrbitMapProperOfIsClosedStatement
import Definitions.hex_5b.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SiegelCoverStatement
import Definitions.hex_43.hex_04.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_BorelHarishChandraStatement
import Definitions.hex_ad.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MatrixKroneckerPowerTensorActionAlgebraStatement
import Definitions.hex_1a.hex_76.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FiniteIntegralClassesClosedOrbit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.ClassFin
open scoped Kronecker ComplexOrder TensorProduct
open GlobalTheory GlobalTheory.ClassFin

theorem GlobalTheory.ClassFin.finite_integral_classes_closed_orbit : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (m : ℕ) (d : Fin m → ℕ) (t : TIdx ι d → ℚ), IsClosed (orb d (fun k => ((t k : ℚ) : ℂ))) → ∀ D : ℕ, 0 < D → ∃ Z : Finset (TIdx ι d → ℚ), ∀ h : Matrix ι ι ℚ, h.det = 1 → (∀ k, ∃ z : ℤ, (D : ℚ) * act d t h k = z) → ∃ γ : Matrix ι ι ℤ, γ.det = 1 ∧ act d t (h * γ.map (Int.cast : ℤ → ℚ)) ∈ Z := by sorry
