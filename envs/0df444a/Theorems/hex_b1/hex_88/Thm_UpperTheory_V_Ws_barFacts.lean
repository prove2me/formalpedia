-- Prove2me | Theorems.hex_b1.hex_88.Thm_UpperTheory_V_Ws_barFacts
-- name    : UpperTheory.V.Ws.barFacts
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T12:53:28.595475+00:00
-- url     : https://prove2.me/theorems/b188e8b0-9610-5109-a00b-6ffc0fcddcfb
-- title:
--   Ws: bar Facts
-- statement:
--   The Ws construction uses the bar Facts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/FrobeniusFields/BarFacts.lean#L33-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/FrobeniusFields/BarFacts.lean#L33-L135

import Definitions.hex_d5.hex_bf.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_FrobeniusFields_ExistsResQ
import Definitions.hex_8c.hex_fa.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_RamifiedLineCharacters_CoefFacts
import Definitions.hex_52.hex_6f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_ExistsStrictHenselianAbsolutelyClosedLocalRing
import Definitions.hex_97.hex_c9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_FrobeniusFields_BarFacts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal IsLocalRing Polynomial UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws

theorem UpperTheory.V.Ws.barFacts :
    ∀ {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {l : ℕ} [Fact l.Prime] {c : Coef l} (D : Raw Ω c), D.Good → (-1 : ResidueField c.O) ≠ 1 ∧ (∀ (x : ResidueField c.O) (j : ℕ), x ^ l ^ j = 1 → x = 1) ∧ (∀ g, Raw.bar D.al g = Raw.bar D.ξ g) ∧ (∀ g, Raw.bar D.th g = Raw.bar D.ξ g * Raw.bar D.Psi g) ∧ (∀ g, Raw.bar D.Psi g = Raw.bar D.om g ^ D.e * Raw.bar D.ψ g) ∧ (∀ g, D.rbar g = 1 ↔ Raw.bar D.ξ g = 1 ∧ Raw.bar D.Psi g = 1) ∧ (∀ (T : Tower D) (w : ℤ × ℤ) (g : G T.F Ω), T.rb w g = Raw.bar D.ξ (resQ T.F g) ^ w.1 * Raw.bar D.Psi (resQ T.F g) ^ (if T.pr then -w.2 else w.2)) ∧ (∃ m : ℕ, l.Coprime m ∧ ∀ g, Raw.bar D.Psi g ^ m = 1) ∧ IsOpen {g | Raw.bar D.Psi g = 1} := by sorry
