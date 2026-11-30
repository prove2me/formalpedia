-- Prove2me | Theorems.hex_c0.hex_f7.Thm_PI_NRL_coeff_mem_P
-- name    : PI.NRL.coeff_mem_P
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:45:19.654454+00:00
-- url     : https://prove2.me/theorems/c0f78ba5-92fe-54fa-996f-3090b02c5b3d
-- title:
--   NRL: coeff mem P
-- statement:
--   The NRL construction uses the coeff mem P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/NormRepresentationLift/HTOsmulRight.lean#L33-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/NormRepresentationLift/HTOsmulRight.lean#L33-L67

import Mathlib
import Definitions.hex_85.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsPrimitiveSub
import Definitions.hex_f0.hex_eb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationLift_ActsByFrameAct
import Definitions.hex_d9.hex_63.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationLift_CoeCj
import Definitions.hex_d0.hex_ab.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationLift_HTOsmulRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open PI PI.NRL
open NumberField IsDedekindDomain Formalism.BasicNotions
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable (Λ : Submodule (𝓞 E) S.V) (hU : Formalism.HermitianLatticesTheory.IsUnimodular S.hT Λ) (hint : IntLat Λ)
  (e : Fin r → S.V) (hind : LinearIndependent E e) (he : ∀ i, e i ∈ Λ) (P : HeightOneSpectrum (𝓞 E))
  (hloc : ∀ x ∈ Λ, x ∈ Submodule.span E (Set.range e) →
    ∃ s : 𝓞 E, s ∉ P.asIdeal ∧ s • x ∈ Submodule.span (𝓞 E) (Set.range e))
include hU hind hloc

theorem PI.NRL.coeff_mem_P (α : Fin r → 𝓞 E)
    (hα : ∀ y ∈ Λ, ∃ o ∈ P.asIdeal, S.hT y (∑ i, α i • e i) = (o : E)) : ∀ i, α i ∈ P.asIdeal := by sorry
