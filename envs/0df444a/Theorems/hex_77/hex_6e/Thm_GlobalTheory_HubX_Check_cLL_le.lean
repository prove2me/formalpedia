-- Prove2me | Theorems.hex_77.hex_6e.Thm_GlobalTheory_HubX_Check_cLL_le
-- name    : GlobalTheory.HubX.Check.cLL_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T12:18:14.817477+00:00
-- url     : https://prove2.me/theorems/776e415a-8c72-5d41-945f-1e007242647e
-- title:
--   Check: c LL le
-- statement:
--   The Check construction uses the c LL le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/TorsionExponentCondition.lean#L131-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/TorsionExponentCondition.lean#L131-L177

import Mathlib
import Definitions.hex_5c.hex_45.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DecompositionInvariantsCondition
import Definitions.hex_19.hex_07.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TorsionExponentCondition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module
open Classical
open GlobalTheory GlobalTheory.HubX GlobalTheory.HubX.Check
variable {D : D7}
variable {L : SizeData₂ D} {HW : HWOf D.loc} {R : KillingConditions.RowK} {X : KillingConditions.HubData D}

theorem GlobalTheory.HubX.Check.cLL_le (L : SizeData₂ D) (i : D.nd.Loc) (u : HeightOneSpectrum (𝓞 D.host.E)) (U : Finset ℤ) (U' : Set ℤ)
    (hU : U' ⊆ U) (hN : U.card ≤ 4 * D.R.n * D.R.nV) (hb : ∀ a ∈ U, -(hOf L : ℤ) ≤ a ∧ a ≤ hOf L) :
    LocalSituation.cLL (D.nd.l i) (LocalSituation.mN (D.nd.l i) 1 (hOf L + hOf L)) (LocalSituation.mN (D.nd.l i) 1 (hOf L + hOf L) - 1) U' 0 1 ≤
      c0of L i u := by sorry
