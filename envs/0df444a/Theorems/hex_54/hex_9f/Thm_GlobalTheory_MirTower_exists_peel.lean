-- Prove2me | Theorems.hex_54.hex_9f.Thm_GlobalTheory_MirTower_exists_peel
-- name    : GlobalTheory.MirTower.exists_peel
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T00:55:53.805655+00:00
-- url     : https://prove2.me/theorems/549fe3ef-80ee-50f7-9776-2e5c5daf483e
-- title:
--   Mir Tower: exists peel
-- statement:
--   The Mir Tower construction uses the exists peel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsEqColGenMulBlkU.lean#L117-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsEqColGenMulBlkU.lean#L117-L151

import Mathlib
import Definitions.hex_14.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WhittakerLawUpperTriangularUnipotentAdelic
import Definitions.hex_6c.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEqColGenMulBlkU
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.CuspRep GlobalTheory.CuspGeneric
open GlobalTheory GlobalTheory.MirTower
variable {R : Type} [CommRing R] {a : ℕ}

theorem GlobalTheory.MirTower.exists_peel {m n : ℕ} (hmn : m ≤ n) {g : GL (Fin a) R} (hg : g ∈ mirU R a m) :
    ∃ u ∈ colGen R a n, ∃ g₀ ∈ mirU R a m, g = u * g₀ ∧
      (∀ i k : Fin a, n ≤ (k : ℕ) → g₀.val i k = (1 : Matrix (Fin a) (Fin a) R) i k) ∧
      ∀ i k : Fin a, (k : ℕ) < n → g₀.val i k = g.val i k := by sorry
