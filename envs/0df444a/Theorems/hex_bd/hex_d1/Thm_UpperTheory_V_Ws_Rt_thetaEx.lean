-- Prove2me | Theorems.hex_bd.hex_d1.Thm_UpperTheory_V_Ws_Rt_thetaEx
-- name    : UpperTheory.V.Ws.Rt.thetaEx
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:06:34.765744+00:00
-- url     : https://prove2.me/theorems/bdd1d37c-0ae8-5df0-bd97-0536e75778cb
-- title:
--   Rt: theta Ex
-- statement:
--   The Rt construction uses the theta Ex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/GradedFlagMoves/ThetaEx.lean#L74-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/GradedFlagMoves/ThetaEx.lean#L74-L114

import Definitions.hex_6b.hex_85.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_NearSplit
import Definitions.hex_b5.hex_da.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CyclotomicInertiaSpan_CycIne
import Definitions.hex_c1.hex_c0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_GradedFlagMoves_ThetaEx
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal IsLocalRing Polynomial UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws

theorem UpperTheory.V.Ws.Rt.thetaEx :
    ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] (l : ℕ) [Fact l.Prime] (w : ℕ), w.Prime → l ∣ w - 1 →
      ∃ θ : G ℚ Ω →* Multiplicative (ZMod l), IsOpen (θ.ker : Set (G ℚ Ω)) ∧ (∀ A, Raw.Away {w} A → Ine (F := ℚ) A ≤ θ.ker) ∧
        ∀ A : ValuationSubring Ω, A.valuation (w : Ω) < 1 → ∃ g ∈ Ine (F := ℚ) A, θ g ≠ 1 := by sorry
