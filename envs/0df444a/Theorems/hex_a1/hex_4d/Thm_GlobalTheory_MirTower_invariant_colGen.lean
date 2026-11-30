-- Prove2me | Theorems.hex_a1.hex_4d.Thm_GlobalTheory_MirTower_invariant_colGen
-- name    : GlobalTheory.MirTower.invariant_colGen
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T07:55:01.113799+00:00
-- url     : https://prove2.me/theorems/a14d4782-53df-59f9-9e2b-f2a35b1a8471
-- title:
--   Mir Tower: invariant col Gen
-- statement:
--   The Mir Tower construction uses the invariant col Gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsEqColGenMulBlkU.lean#L168-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsEqColGenMulBlkU.lean#L168-L175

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

theorem GlobalTheory.MirTower.invariant_colGen {β : Sort*} {n : ℕ} {S : Type} [CommRing S] (φ : GL (Fin a) R →* GL (Fin a) S)
    (Φ : GL (Fin a) S → β) (h : ∀ k, n ≤ k → ∀ (y : UnipotentBlockColumnIndex a k k → R) g, Φ (φ (blkU y) * g) = Φ g)
    {u : GL (Fin a) R} (hu : u ∈ colGen R a n) (g : GL (Fin a) S) : Φ (φ u * g) = Φ g := by sorry
