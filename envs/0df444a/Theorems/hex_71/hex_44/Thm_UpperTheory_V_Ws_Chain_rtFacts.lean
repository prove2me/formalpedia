-- Prove2me | Theorems.hex_71.hex_44.Thm_UpperTheory_V_Ws_Chain_rtFacts
-- name    : UpperTheory.V.Ws.Chain.rtFacts
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T12:22:36.599309+00:00
-- url     : https://prove2.me/theorems/714488b6-4aca-5c91-836f-0e617c25da63
-- title:
--   Chain: rt Facts
-- statement:
--   The Chain construction uses the rt Facts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/ResidualChains/RtFacts.lean#L52-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/ResidualChains/RtFacts.lean#L52-L73

import Definitions.hex_6b.hex_85.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_NearSplit
import Definitions.hex_78.hex_1e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_EntryMem
import Definitions.hex_6b.hex_9c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PublishedTheorems_FerreroWashington
import Definitions.hex_32.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_ResidualChains_RtFacts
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

theorem UpperTheory.V.Ws.Chain.rtFacts :
    ∀ {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {l : ℕ} [Fact l.Prime] {c : Coef l} (D : Raw Ω c), D.Good → ∀ T : Tower D, T.Ok → ∀ (k : Type) [Field k] (a : c.O →+* k), (∀ x ∈ maximalIdeal c.O, a x = 0) →
      (∀ w ∈ roots, a ((frQ D T.pr (resQ T.F T.g0)).rt w (resQ T.F T.g0)) ≠ 1) ∧
      ∀ w g, a ((T.fr ∅).rt w g) = 1 ↔ T.rb w g = 1 := by sorry
