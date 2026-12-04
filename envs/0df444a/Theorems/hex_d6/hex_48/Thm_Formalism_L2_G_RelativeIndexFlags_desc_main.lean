-- Prove2me | Theorems.hex_d6.hex_48.Thm_Formalism_L2_G_RelativeIndexFlags_desc_main
-- name    : Formalism.L2.G.RelativeIndexFlags.desc_main
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T23:25:46.708836+00:00
-- url     : https://prove2.me/theorems/d648776c-f6d3-5a81-88f7-85f5015d8440
-- title:
--   Relative Index Flags: desc main
-- statement:
--   The Relative Index Flags construction uses the desc main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/IntegralWeylLatticeSpan/CoreDesc.lean#L79-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/IntegralWeylLatticeSpan/CoreDesc.lean#L79-L191

import Definitions.hex_1b.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_WeylLatticeDescent
import Definitions.hex_69.hex_a4.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_CoreDesc
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.RelativeIndexFlags
variable {LL Kf ι : Type} [Field LL] [Field Kf] [Algebra LL Kf]

theorem Formalism.L2.G.RelativeIndexFlags.desc_main (A : Subring Kf) (hA : ∀ x : Kf, x ∈ A ∨ x⁻¹ ∈ A) (R0 : Subring LL)
    (hR0 : ∀ x, x ∈ R0 ↔ algebraMap LL Kf x ∈ A) :
    ∀ (n : ℕ) (t : Finset (MvPolynomial ι LL)), t.card = n → ∀ c : MvPolynomial ι LL → Kf, (∀ x ∈ t, c x ∈ A) →
    ∀ Q : MvPolynomial ι LL, ∑ x ∈ t, C (c x) * map (algebraMap LL Kf) x = map (algebraMap LL Kf) Q →
    Q ∈ Submodule.span R0 (t : Set (MvPolynomial ι LL)) := by sorry
