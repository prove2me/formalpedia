-- Prove2me | Theorems.hex_50.hex_2d.Thm_GlobalTheory_NormalCore_PvTransport_comp_mem
-- name    : GlobalTheory.NormalCore.PvTransport.comp_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T09:13:00.766159+00:00
-- url     : https://prove2.me/theorems/502d3f88-0973-5ca9-ae4e-9e7f688ae699
-- title:
--   Pv Transport: comp mem
-- statement:
--   The Pv Transport construction uses the comp mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FullRankBilinearInvariantScaling.lean#L13-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FullRankBilinearInvariantScaling.lean#L13-L23

import Mathlib
import Definitions.hex_76.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScaledBoxRadiiAtEntry
import Definitions.hex_e8.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentInvariantFunctionalTwoDim
import Definitions.hex_d0.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClopenIntegrabilityFullRankOrbit
import Definitions.hex_e5.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRankBilinearInvariantScaling
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix GlobalTheory.SplitFlip GlobalTheory.FullRankCoinv GlobalTheory.RankCoinv GlobalTheory.NormalCore
noncomputable section
open GlobalTheory GlobalTheory.NormalCore GlobalTheory.NormalCore.PvTransport
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.NormalCore.PvTransport.comp_mem {n d : ℕ} (ν : kˣ →* ℂˣ) (g : GL (Fin n) k) (h : GL (Fin d) k)
    {Ψ : Matrix (Fin n) (Fin d) k → ℂ} (hΨ : Ψ ∈ fullRk k n d) :
    (fun Y => Ψ ((g.1)ᵀ * Y * h.1)) ∈ fullRk k n d := by sorry
