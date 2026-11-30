-- Prove2me | Theorems.hex_da.hex_ce.Thm_UpperTheory_fInert_sub_eatI_le_orbit_average_sub_errors
-- name    : UpperTheory.fInert_sub_eatI_le_orbit_average_sub_errors
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T06:20:28.136135+00:00
-- url     : https://prove2.me/theorems/dace37ab-5624-516b-ad7a-85f5b74bf7dc
-- title:
--   Upper Theory: f Inert sub eat I le orbit average sub errors
-- statement:
--   The Upper Theory construction uses the f Inert sub eat I le orbit average sub errors property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/OrbitLabellings/FInertSubEatILeOrbitAverageSubErrors.lean#L7-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/OrbitLabellings/FInertSubEatILeOrbitAverageSubErrors.lean#L7-L71

import Mathlib
import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Definitions.hex_77.hex_78.Def_Development_AutomorphicArithmetic_OrbitLabellings_FInertSubEatILeOrbitAverageSubErrors
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Classical

theorem UpperTheory.fInert_sub_eatI_le_orbit_average_sub_errors :
    ∀ (D : D7) (L : SizeData₂ D) (X : Inst D L) (K : Consts) (E : OrbitPlaces.Ent D) (ce : ErrC) (C6 C : ℝ),
    OrbitPlaces.Shape D L X E → OrbitPlaces.CLarge C6 C K ce → ce.Large →
    ∀ p : ℕ, p.Prime → 5 ≤ p → IsCs D p → (p : ℝ) ≤ L.sc.X'' D.R.n → ∀ i < D.R.m,
    FInert D (i + 1) p - EatI L K ce (i + 1) p ≤
      (∑ z ∈ kindBC D p, FOrb D (i + 1) p z) / (nP D p : ℝ) -
        ((D.R.k : ℝ) - 1) * (∑ z ∈ kindBC D p, wPl D (i + 1) z) / (p : ℝ) ^ 3 - 8 * (∑ z ∈ kindBC D p, wPl D (i + 1) z) / p -
        3 * (D.R.f : ℝ) * Nm D ^ 2 * Real.logb p L.sc.a := by sorry
