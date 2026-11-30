-- Prove2me | Theorems.hex_87.hex_8a.Thm_Formalism_MainNotions_SelectionLemmas_Pf_T_Af_card_sum
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.T.Af_card_sum
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T12:59:26.364896+00:00
-- url     : https://prove2.me/theorems/878abd2f-888f-538c-9877-f8f4119ec50d
-- title:
--   T: Af card sum
-- statement:
--   The T construction uses the Af card sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/TailTGlueT.lean#L97-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/TailTGlueT.lean#L97-L103

import Definitions.hex_ab.hex_d8.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_DplusLeBeA
import Definitions.hex_3f.hex_22.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_TailTGlueT
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf Formalism.MainNotions.SelectionLemmas.Pf.T
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas
variable {N r K : ℕ}
variable {n0 : ℕ} {LL : Letters (Fin N)} {B : Fin N → ℕ} {od : Fin N → Fin N} {bb : Fin N → ℝ} {a La : ℝ} {p : ℕ}
open Classical

theorem Formalism.MainNotions.SelectionLemmas.Pf.T.Af_card_sum (hfin : (SAll (r := r) (K := K) LL n0 B).Finite) (s : ℕ) (hs : s < N)
    (μ0 : Fin (N + 1) → Fin (r + K) → ℤ) (E : Finset (Fin (r + K) → ℤ))
    (hE : ∀ q ∈ Af hfin s μ0, q.1 (⟨s, hs⟩ : Fin N).succ ∈ E) :
    (Af hfin s μ0).card = ∑ la' ∈ E, (Af hfin (s + 1) (Function.update μ0 (⟨s, hs⟩ : Fin N).succ la')).card := by sorry
