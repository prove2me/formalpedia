-- Prove2me | Theorems.hex_4e.hex_36.Thm_UpperTheory_V_Ws_Lk_halfEx
-- name    : UpperTheory.V.Ws.Lk.halfEx
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T12:25:31.399247+00:00
-- url     : https://prove2.me/theorems/4e366c99-e8ac-5e6f-b98b-3b69bd5a9fa5
-- title:
--   Lk: half Ex
-- statement:
--   The Lk construction uses the half Ex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/UnipotentIdempotents/HalfEx.lean#L196-L232
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/UnipotentIdempotents/HalfEx.lean#L196-L232

import Definitions.hex_a4.hex_cd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_UnipotentIdempotents_TCont
import Definitions.hex_bf.hex_53.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_FrobeniusDensity_RootChar
import Definitions.hex_f6.hex_4b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_AutomorphicCharacters_AuChi
import Definitions.hex_b1.hex_b9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_LocalRingsCompletion_dvrFinite
import Definitions.hex_7f.hex_9c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_UnipotentIdempotents_HalfEx
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker
import Theorems.hex_9f.hex_8f.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_ker

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal IsLocalRing Polynomial UpperTheory.V UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws GlobalTheory.GalOfCusp UpperTheory.V.Ws.Lk

theorem UpperTheory.V.Ws.Lk.halfEx :
    ∀ {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {l : ℕ} [Fact l.Prime] {c : Coef l} {D : Raw Ω c}, D.Good → ∃ γ : G ℚ Ω →* (PadicAlgCl l)ˣ, Continuous γ ∧ (∀ g, ‖(γ g : PadicAlgCl l) - 1‖ < 1) ∧ (∀ g, γ g ^ 2 * toQ D.om g = cycBar ℚ Ω l g) ∧ (cycZ ℚ Ω l).ker ≤ γ.ker := by sorry
