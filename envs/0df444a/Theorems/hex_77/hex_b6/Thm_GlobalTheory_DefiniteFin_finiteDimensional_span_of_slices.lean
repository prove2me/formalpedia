-- Prove2me | Theorems.hex_77.hex_b6.Thm_GlobalTheory_DefiniteFin_finiteDimensional_span_of_slices
-- name    : GlobalTheory.DefiniteFin.finiteDimensional_span_of_slices
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T11:34:43.694544+00:00
-- url     : https://prove2.me/theorems/77b6ba5e-4b44-5541-b966-04b5a055c744
-- title:
--   Definite Fin: finite Dimensional span of slices
-- statement:
--   The Definite Fin construction uses the finite Dimensional span of slices property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteDimensionalCuspFormsDefiniteUnitaryFlagDom.lean#L16-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteDimensionalCuspFormsDefiniteUnitaryFlagDom.lean#L16-L107

import Mathlib
import Definitions.hex_c3.hex_af.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsArchOne
import Definitions.hex_c0.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_PoincareCuspForms_SmallUnipotentElements
import Definitions.hex_e8.hex_76.Def_ReciprocityTheory_SemistableReduction_LatAll
import Definitions.hex_e3.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DefiniteFrameLeadingMinorsSignStatement
import Definitions.hex_2a.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameSectionSliceEqPolyDivDetPowStatement
import Definitions.hex_fd.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalCuspFormsDefiniteUnitaryFlagDom
import Theorems.hex_ad.hex_27.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_pi
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_a3.hex_21.Thm_GlobalTheory_FiniteCoh_pi
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_83.hex_34.Thm_PI_TCS_TrE_span

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField Module ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.IndefiniteRowSideFullHecke.FrameWeightGapBounds GlobalTheory.ShareOn
open GlobalTheory GlobalTheory.DefiniteFin

theorem GlobalTheory.DefiniteFin.finiteDimensional_span_of_slices (ι : Type) [Fintype ι] [DecidableEq ι] (A : ι → Type) (D : ∀ i, Set (A i))
    (W : ∀ i, Submodule ℂ (A i → ℂ)) (hW : ∀ i, FiniteDimensional ℂ (W i)) (Dom : Set (∀ i, A i))
    (hDom : Dom = Set.univ.pi D) (S : Set ((∀ i, A i) → ℂ))
    (hS : ∀ g ∈ S, ∀ x ∈ Dom, ∀ i, ∃ w ∈ W i, ∀ t ∈ D i, g (Function.update x i t) = w t) :
    FiniteDimensional ℂ (Submodule.span ℂ ((fun g : (∀ i, A i) → ℂ => fun x : Dom => g x) '' S)) := by sorry
