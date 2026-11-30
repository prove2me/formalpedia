-- Prove2me | Theorems.hex_ca.hex_27.Thm_Formalism_MainNotions_SelectionLemmas_Pf_mem_vg_A
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.mem_vg_A
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:46:59.578004+00:00
-- url     : https://prove2.me/theorems/ca272eb6-23ae-5123-98b4-adf45f4dffd4
-- title:
--   Pf: mem vg A
-- statement:
--   The Pf construction uses the mem vg A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/DiscPowerMonomialMemSupported.lean#L134-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/DiscPowerMonomialMemSupported.lean#L134-L157

import Definitions.hex_2e.hex_9f.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_DiscPowerTimesMonomial
import Definitions.hex_ec.hex_d3.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_DiscPowerMonomialMemSupported
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.G.Joints.StandardMonomialSpace
variable {p n' r K : ℕ} [NeZero n'] [NeZero r] [NeZero K] {X : Dat n' r}

theorem Formalism.MainNotions.SelectionLemmas.Pf.mem_vg_A (D : Formalism.BasicNotions.D7) (hB2 : admB2 D) (hX : X.Hyp p K) (O : Type) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] (j : ℤ) (b : ℤ → ℕ)
    (q : (Fin (segN X.F j + 1) → Fin (r + K) → ℤ) × (ℤ → Finset (Fin K)) × (Fin r × Fin r → ℕ))
    (S : Set ℤ) (hS : ∀ a : Fin r, X.F.fr (j - 1) a.val ∈ S) (a : ℤ)
    (ha : (a : WithTop ℤ) ≤ valS LZ S (X.memPl K O j q.1)) :
    (((X.m0 K : ℤ) + a : ℤ) : WithTop ℤ) ≤ valS LZ S (X.memA p K O j b q) := by sorry
