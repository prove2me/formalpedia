-- Prove2me | Theorems.hex_5a.hex_5f.Thm_GlobalTheory_PurFree_exists_span_fin_pred
-- name    : GlobalTheory.PurFree.exists_span_fin_pred
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:01:29.960372+00:00
-- url     : https://prove2.me/theorems/5a5f7c48-d85e-44a9-a508-9179c4b47b42
-- title:
--   Pur Free: exists span fin pred
-- statement:
--   The Pur Free construction uses the exists span fin pred property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FreeOfIsIntegrallyClosed.lean#L31-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FreeOfIsIntegrallyClosed.lean#L31-L36

import Mathlib
import Definitions.hex_33.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RegularLocalRingNormalDomain
import Definitions.hex_1d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MemRangeOfForallHeightEqOneOfIsReflexive
import Definitions.hex_c8.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FreeOfIsIntegrallyClosed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory GlobalTheory.PurFree

theorem GlobalTheory.PurFree.exists_span_fin_pred {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (n : ℕ)
    (e : Fin n → M) (he : Submodule.span R (Set.range e) = ⊤) (a : Fin n → R)
    (ha : ∑ i, a i • e i = 0) (j : Fin n) (hj : IsUnit (a j)) :
    ∃ e' : Fin (n - 1) → M, Submodule.span R (Set.range e') = ⊤ := by sorry
