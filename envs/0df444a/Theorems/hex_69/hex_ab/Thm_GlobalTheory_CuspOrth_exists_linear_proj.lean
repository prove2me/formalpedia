-- Prove2me | Theorems.hex_69.hex_ab.Thm_GlobalTheory_CuspOrth_exists_linear_proj
-- name    : GlobalTheory.CuspOrth.exists_linear_proj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-14T05:46:43.275972+00:00
-- url     : https://prove2.me/theorems/69abde7d-d9f2-5d13-a089-97f28015b31a
-- title:
--   Cusp Orth: exists linear proj
-- statement:
--   The Cusp Orth construction uses the exists linear proj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsEquivariantProj.lean#L91-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsEquivariantProj.lean#L91-L102

import Mathlib
import Definitions.hex_98.hex_73.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemBddFormsOfWithSmoothings
import Definitions.hex_83.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AutomorphicFormsFiniteGL
import Definitions.hex_45.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspRapidDecaySiegelGLOfFinite
import Definitions.hex_e3.hex_83.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdeleModuleDetDiagUnitsPosIdele
import Definitions.hex_18.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsLocCompAndIsLocLoc
import Definitions.hex_d2.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspFormLinearCombination
import Definitions.hex_1d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsIsOpenIsCompact
import Definitions.hex_67.hex_88.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsUnitaryOfCharIff
import Definitions.hex_d1.hex_52.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivariantProj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix GlobalTheory.AutomorphicL2Unitary GlobalTheory.UnitaryBC GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.Petersson GlobalTheory.Published Formalism.L2.Host Filter Topology
open scoped ComplexConjugate
noncomputable section
open GlobalTheory GlobalTheory.CuspOrth
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ} {ω : HChar E}
  (μ : Measure (GA E a)) [μ.IsHaarMeasure]

theorem GlobalTheory.CuspOrth.exists_linear_proj (hω : ω.IsUnitary) {D W : Submodule ℂ (Sm E a)} (hD : D ≤ bddSm ω) (hW : W ≤ bddSm ω)
    (h : ∀ ψ ∈ W, ∃ p ∈ D, ∀ x ∈ D, ip μ x ψ = ip μ x p) :
    ∃ P : W →ₗ[ℂ] D, ∀ ψ : W, ∀ x ∈ D, ip μ x ψ.1 = ip μ x (P ψ).1 := by sorry
