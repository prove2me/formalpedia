-- Prove2me | Theorems.hex_96.hex_e4.Thm_GlobalTheory_Proof_LatticeNormalFormUnipotent_exists_unip
-- name    : GlobalTheory.Proof.LatticeNormalFormUnipotent.exists_unip
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T20:29:42.552002+00:00
-- url     : https://prove2.me/theorems/96e42a37-1e70-57a9-8cd8-c4d3b229e634
-- title:
--   Lattice Normal Form Unipotent: exists unip
-- statement:
--   The Lattice Normal Form Unipotent construction uses the exists unip property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/LatticeNormalFormUnipotent.lean#L89-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/LatticeNormalFormUnipotent.lean#L89-L143

import Mathlib
import Definitions.hex_90.hex_5a.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_LatticeNormalFormUnipotent
import Definitions.hex_4e.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LatticeNormalFormUnipotent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.LatticeNormalFormUnipotent
open GlobalTheory.IndefiniteRowSideFullHecke.FlagUnipotentSemidirect Module
variable {F Y : Type} [Field F] [AddCommGroup Y] [Module F Y] {c : ℕ}

theorem GlobalTheory.Proof.LatticeNormalFormUnipotent.exists_unip [FiniteDimensional F Y] {X : Submodule F Y} {a : Fin c → Y}
    (p : Y →ₗ[F] X) (φ : Fin c → Y →ₗ[F] F)
    (hX : ∀ i, ∀ x ∈ X, φ i x = 0) (ha : ∀ i j, φ i (a j) = if j = i then 1 else 0)
    (hy : ∀ y, y = p y + ∑ i, φ i y • a i)
    (u : Fin c → Y) (hu1 : ∀ i, φ i (u i) = 1) (hu0 : ∀ i j, i < j → φ j (u i) = 0) :
    ∃ n : Y ≃ₗ[F] Y, (∀ x ∈ X, n x = x) ∧ (∀ i, n (u i) = a i) ∧ ∀ i, n (a i) - a i ∈ flag X a i := by sorry
