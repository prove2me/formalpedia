-- Prove2me | Theorems.hex_70.hex_ec.Thm_UpperTheory_V_Ws_Chain_exists_residual_datum_over_restriction_to_rationals
-- name    : UpperTheory.V.Ws.Chain.exists_residual_datum_over_restriction_to_rationals
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:12:52.60202+00:00
-- url     : https://prove2.me/theorems/70ec824e-dc11-5902-86b0-e6454e0b7fb2
-- title:
--   Chain: exists residual datum over restriction to rationals
-- statement:
--   The Chain construction uses the exists residual datum over restriction to rationals property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/ResidualChains/ExistsResidualDatumOverRestrictionToRationals.lean#L9-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/ResidualChains/ExistsResidualDatumOverRestrictionToRationals.lean#L9-L139

import Definitions.hex_84.hex_c8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_CompactIntegralFields_ContResQ
import Definitions.hex_2f.hex_dc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_AdTransfer
import Definitions.hex_08.hex_4d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_RootsOfUnityShapes_PlaceMove
import Definitions.hex_96.hex_eb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_GradedFlagMoves_FlagNew
import Definitions.hex_93.hex_e6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_GradedFlagMoves_FlagMove
import Definitions.hex_4e.hex_76.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_ResidualChains_ExistsResidualDatumOverRestrictionToRationals
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal IsLocalRing Polynomial UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws

theorem UpperTheory.V.Ws.Chain.exists_residual_datum_over_restriction_to_rationals :
    CohomologyHyp → ∀ {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {l : ℕ} [Fact l.Prime] {c : Coef l} (D : Raw Ω c) (T : Tower D), T.Fit → ∀ (k : Type) [Field k] (a : c.O →+* k), (∀ x ∈ maximalIdeal c.O, a x = 0) →
      ∀ c₀ : PD Unit (G ℚ Ω) k, (frQ D T.pr (resQ T.F T.g0)).IsRes a c₀ → c₀.In nP →
      ∃ s : PD T.ι (G T.F Ω) k, (T.fr ∅).IsRes a s ∧ T.OverQ c₀ s := by sorry
