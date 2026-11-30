-- Prove2me | Theorems.hex_93.hex_93.Thm_GlobalTheory_ChooseForms_single_field
-- name    : GlobalTheory.ChooseForms.single_field
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T21:44:15.615341+00:00
-- url     : https://prove2.me/theorems/93936f8f-56cf-568d-ae95-1713a356dd4e
-- title:
--   Choose Forms: single field
-- statement:
--   The Choose Forms construction uses the single field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsElementsSelmerFormsSmallCorank.lean#L427-L465
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsElementsSelmerFormsSmallCorank.lean#L427-L465

import Mathlib
import Definitions.hex_ce.hex_15.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsDualDualRep
import Definitions.hex_27.hex_21.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNineTermTransgressionZeroApply_433ca0b5d42a991a
import Definitions.hex_21.hex_6c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CohDimTwoLocalOfLocalFiniteness_b2c2e165733ad400
import Definitions.hex_6b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ContinuousCycMod_abd9886c27059cc0
import Definitions.hex_48.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPlaceOverMoveValCc
import Definitions.hex_d5.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAlternatingFormLeftCorankLeOneStatement
import Definitions.hex_11.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemilinearCoefficientMapCocycles
import Definitions.hex_89.hex_8b.Def_Development_AutomorphicArithmetic_CyclotomicBounds_CyclotomicOrders_ExistsCycZPowNeOne
import Definitions.hex_05.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsElementsSelmerFormsSmallCorank
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.SelFun GlobalTheory.Published GlobalTheory.ResSel
open GlobalTheory GlobalTheory.ChooseForms
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N} (bkP : BKPh X)
  (i : X.Tw) (s : X.Sig i)
open GlobalTheory.TwistDet
variable (K : Type) [Field K] [Algebra (X.O0 i) K] [TopologicalSpace K] [DiscreteTopology K]

theorem GlobalTheory.ChooseForms.single_field (hK : IsRes i K) {ρ : GE N →* GL (Fin D.R.r) (X.O0 i)} (hρ : IsDual i s ρ) (hsd : SelfDual i s)
    (h1 : SpanOdd i s) (h2 : SpanTwo i s) (h3 : EqDim bkP i s) :
    ∃ R₀ : ℕ, ∀ z, IsTameInertiaElementAtTwistPrime X i z → ∀ L, Small i s L z → ∃ (h : Fin R₀ → GE N) (U : Subgroup (GE N)), (∀ a, h a ∈ L) ∧
      IsOpen (U : Set (GE N)) ∧ U.Normal ∧ ∀ (R : ℕ) (φ : Fin R → GE N), (∀ a, ∃ b g, g * φ b * g⁻¹ * (h a)⁻¹ ∈ U) →
        Body (cConj X) (selOn bkP i (Tgl i s) (1 : GE N →* Kˣ) K ∅) (selOn bkP i ρ (1 : GE N →* Kˣ) K ∅) φ
          (if nu X i = 0 then 0 else 1) := by sorry
