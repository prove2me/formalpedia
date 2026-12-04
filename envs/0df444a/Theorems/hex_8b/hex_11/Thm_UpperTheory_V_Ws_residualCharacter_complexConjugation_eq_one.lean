-- Prove2me | Theorems.hex_8b.hex_11.Thm_UpperTheory_V_Ws_residualCharacter_complexConjugation_eq_one
-- name    : UpperTheory.V.Ws.residualCharacter_complexConjugation_eq_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T12:55:03.263488+00:00
-- url     : https://prove2.me/theorems/8b114b19-f1bc-5c5d-a616-ba96dd4375fa
-- title:
--   Ws: residual Character complex Conjugation eq one
-- statement:
--   The Ws construction uses the residual Character complex Conjugation eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/RealPlaceConjugation/EvenRt.lean#L8-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/RealPlaceConjugation/EvenRt.lean#L8-L39

import Definitions.hex_56.hex_42.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_RbUVal
import Definitions.hex_6b.hex_9c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PublishedTheorems_FerreroWashington
import Definitions.hex_c2.hex_40.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_RealPlaceConjugation_CcConj
import Definitions.hex_a2.hex_0a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_RealPlaceConjugation_EvenRt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal IsLocalRing UpperTheory.V.Base UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws UpperTheory.V.Two
open scoped Classical

theorem UpperTheory.V.Ws.residualCharacter_complexConjugation_eq_one :
    ∀ {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {l : ℕ} [Fact l.Prime] {c : Coef l} (D : Raw Ω c), D.Good → ∀ (T : Tower D) (σ : G T.F Ω), IsCC σ → ∀ w ∈ [0, wPs, -wPs], T.rbU w σ = 1 := by sorry
