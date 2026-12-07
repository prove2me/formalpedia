-- Prove2me | Theorems.hex_c9.hex_cc.Thm_GlobalTheory_DetFibre_exists_complete_of_idem
-- name    : GlobalTheory.DetFibre.exists_complete_of_idem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T12:50:22.556909+00:00
-- url     : https://prove2.me/theorems/c9cc603a-4f09-5c0f-b8b6-20a604e8e889
-- title:
--   Det Fibre: exists complete of idem
-- statement:
--   The Det Fibre construction uses the exists complete of idem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsUnramifiedFieldFibres.lean#L14-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsUnramifiedFieldFibres.lean#L14-L96

import Mathlib
import Definitions.hex_5a.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsUnitaryOfTraceEq
import Definitions.hex_b2.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsWeightZeroSectionOfPeriodSpaceFunction
import Definitions.hex_07.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsDatumRankOne
import Definitions.hex_b1.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CoeffFieldAlgClosedFunctionFieldOfTorsionDefined
import Definitions.hex_14.hex_51.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCoeffFieldCurveStatement
import Definitions.hex_ff.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUnramifiedFieldFibres
import Theorems.hex_e8.hex_d5.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantConjugateTransfer_cs
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj GlobalTheory.Member
open scoped TensorProduct Matrix
open GlobalTheory.CompRat
open GlobalTheory GlobalTheory.DetFibre

theorem GlobalTheory.DetFibre.exists_complete_of_idem {R ι A : Type} [CommRing R] [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A]
    (a₀ : A) (χ : ι → R) (hχ : ∀ i, χ i * χ i = χ i) (t : ι → A) :
    ∃ cs : A → R, (∀ a, cs a * cs a = cs a) ∧ (∀ a b, a ≠ b → cs a * cs b = 0) ∧ ∑ a, cs a = 1 ∧
      (∀ S : Subring R, (∀ i, χ i ∈ S) → ∀ a, cs a ∈ S) ∧
      ∀ (T : Type) [CommRing T] (φ : R →+* T) (i : ι), (∀ j, φ (χ j) = if i = j then 1 else 0) →
        ∀ a, φ (cs a) = if t i = a then 1 else 0 := by sorry
