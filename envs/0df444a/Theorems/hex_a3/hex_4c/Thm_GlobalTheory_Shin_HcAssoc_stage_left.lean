-- Prove2me | Theorems.hex_a3.hex_4c.Thm_GlobalTheory_Shin_HcAssoc_stage_left
-- name    : GlobalTheory.Shin.HcAssoc.stage_left
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:37:53.510281+00:00
-- url     : https://prove2.me/theorems/a34c036b-362d-5ff4-8faf-178fc3d33490
-- title:
--   Hc Assoc: stage left
-- statement:
--   The Hc Assoc construction uses the stage left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarishChandraInductionGLAssoc.lean#L112-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarishChandraInductionGLAssoc.lean#L112-L127

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_6c.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBlockParabolicSubgroupLeviProjectionStatement
import Definitions.hex_31.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraInductionGLAssoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Shin GlobalTheory.Shin.HcAssoc
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
variable {F : Type} [Field F]

theorem GlobalTheory.Shin.HcAssoc.stage_left [Fintype F] {m c n : ℕ} (hn : n = m + c) (k : ℂ) (φ Fm : GL (Fin m) F → ℂ)
    (γ : GL (Fin c) F → ℂ) (hF : ∀ u, Fm u = k * ∑ h : GL (Fin m) F, φ (h⁻¹ * u * h)) (x : GL (Fin n) F) :
    hcT m c (fun u v => Fm u * γ v) n x =
      k * (Nat.card (GL (Fin m) F) : ℂ) * hcT m c (fun u v => φ u * γ v) n x := by sorry
