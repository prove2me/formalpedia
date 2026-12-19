-- Prove2me | Theorems.hex_83.hex_0b.Thm_UpperTheory_V_Ws_Pt_twWts
-- name    : UpperTheory.V.Ws.Pt.twWts
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T14:07:13.618757+00:00
-- url     : https://prove2.me/theorems/830bb822-eaa9-5886-bef3-67f54bb0fd77
-- title:
--   Pt: tw Wts
-- statement:
--   The Pt construction uses the tw Wts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/ResidueFlagPoints/TwWts.lean#L16-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/ResidueFlagPoints/TwWts.lean#L16-L34

import Definitions.hex_dc.hex_a1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_ResidueFlagPoints_ResLeCont
import Definitions.hex_ce.hex_47.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_ResidueFlagPoints_TwWts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal IsLocalRing Polynomial UpperTheory.V UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws GlobalTheory.CuspRep GlobalTheory.GalOfCusp

theorem UpperTheory.V.Ws.Pt.twWts :
    ∀ {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {l : ℕ} [Fact l.Prime] {c : Coef l} {D : Raw Ω c} {T : Tower D} {c' : Coef l} {h : c.O ≤ c'.O} (K : Link T c' h) (n : ℕ) (A : ValuationSubring Ω), A.valuation (l : Ω) < 1 → ∃ (e : ℤ) (k : ℕ), 0 < k ∧ Even (e + n) ∧ ∀ g ∈ Ine (F := T.L) A, (K.twc n g ^ 2 * cycBar T.L Ω l g ^ (-e)) ^ k = 1 := by sorry
