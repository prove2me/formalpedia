-- Prove2me | Theorems.hex_8f.hex_5d.Thm_GlobalTheory_LieDisc_mem_endLat_of_trace_integral
-- name    : GlobalTheory.LieDisc.mem_endLat_of_trace_integral
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:45:57.003805+00:00
-- url     : https://prove2.me/theorems/8f5d14fe-b3ec-4df8-9ab5-21f703ea99d6
-- title:
--   Lie Disc: mem end Lat of trace integral
-- statement:
--   The Lie Disc construction uses the mem end Lat of trace integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemEndLatticeOfTraceDual.lean#L34-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemEndLatticeOfTraceDual.lean#L34-L40

import Definitions.hex_3c.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmulMemOfIsIntegral
import Definitions.hex_eb.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemEndLatticeOfTraceDual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.UCls GlobalTheory.SUVol ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.LieDisc
open GlobalTheory GlobalTheory.LieDisc
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}

theorem GlobalTheory.LieDisc.mem_endLat_of_trace_integral (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ)
    (G : Matrix (Fin r) (Fin r) E) (Λ : Submodule (𝓞 E) (Fin r → E)) (Y : Matrix (Fin r) (Fin r) E)
    (hΛ : SelfDualLat G Λ) (hY : ∀ Z ∈ endLat Λ, IsIntegral ℤ (Y * Z).trace) : Y ∈ endLat Λ := by sorry
