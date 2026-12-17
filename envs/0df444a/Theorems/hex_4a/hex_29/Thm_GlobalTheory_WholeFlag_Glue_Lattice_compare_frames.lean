-- Prove2me | Theorems.hex_4a.hex_29.Thm_GlobalTheory_WholeFlag_Glue_Lattice_compare_frames
-- name    : GlobalTheory.WholeFlag.Glue.Lattice.compare_frames
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T15:24:00.309801+00:00
-- url     : https://prove2.me/theorems/4a29080d-eaa7-5cde-9918-c711351c1a72
-- title:
--   Lattice: compare frames
-- statement:
--   The Lattice construction uses the compare frames property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompareFrames.lean#L59-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompareFrames.lean#L59-L118

import Mathlib
import Definitions.hex_58.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullFrameRight
import Definitions.hex_e9.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompareFrames
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.WholeFlag GlobalTheory.WholeFlag.Glue
open scoped Matrix
set_option autoImplicit false
open GlobalTheory GlobalTheory.WholeFlag GlobalTheory.WholeFlag.Glue GlobalTheory.WholeFlag.Glue.Lattice
variable {K : Type} [Field K]

theorem GlobalTheory.WholeFlag.Glue.Lattice.compare_frames : ∀ {K : Type} [Field K] (w : AbsoluteValue K ℝ) (O : ValuationSubring K), (∀ x, x ∈ O ↔ w x ≤ 1) → ∀ {g : ℕ} (Ha Hb : Matrix (Fin (g + g)) (Fin g) K) (βa βb : Matrix (Fin g) (Fin g) K) (τa τb : Fin g → Fin (g + g)) (Ma : Matrix (Fin (g + g)) (Fin (g + g)) K), βa.BlockTriangular id → βb.BlockTriangular id → (∀ k, βa k k ≠ 0) → (∀ k, βb k k ≠ 0) → (∀ r k, w ((Ha * βa) r k) ≤ 1) → (∀ r k, w ((Hb * βb) r k) ≤ 1) → w (rowSel τa * (Ha * βa)).det = 1 → w (rowSel τb * (Hb * βb)).det = 1 → (∀ u, (∀ r, w ((Ha *ᵥ u) r) ≤ 1) → ∀ r, w ((Hb *ᵥ u) r - (Ha *ᵥ u) r) < 1) → (∀ u, (∀ r, w ((Hb *ᵥ u) r) ≤ 1) → ∀ r, w ((Ha *ᵥ u) r - (Hb *ᵥ u) r) < 1) → (∀ r c, w (Ma r c) ≤ 1) → w Ma.det = 1 → (∀ r (k : Fin g), Ma r (Fin.castAdd g k) = (Ha * βa) r k) → ∀ (k : Fin g) (i : Fin (g + g)), ((k : ℕ) < i → w ((Ma⁻¹ * (Hb * βb)) i k) < 1) ∧ w ((Ma⁻¹ * (Hb * βb)) (Fin.castAdd g k) k - βb k k / βa k k) < 1 := by sorry
