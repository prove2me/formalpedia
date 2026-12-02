-- Prove2me | Theorems.hex_5b.hex_cc.Thm_GlobalTheory_EdgeAlg_conj_mem_ggeo
-- name    : GlobalTheory.EdgeAlg.conj_mem_ggeo
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T18:25:55.125849+00:00
-- url     : https://prove2.me/theorems/5bcc4336-0fc2-5ec7-9c6a-ce4ef385a99a
-- title:
--   Edge Alg: conj mem ggeo
-- statement:
--   The Edge Alg construction uses the conj mem ggeo property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EdgeClassCupProductGeometric.lean#L78-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EdgeClassCupProductGeometric.lean#L78-L87

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_12.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricLevelH1CoboundaryStatement
import Definitions.hex_4e.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EdgeClassCupProductGeometric
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois
open GlobalTheory GlobalTheory.EdgeAlg
open GlobalTheory.K5.Basic
variable {p : ℕ} [hp : Fact p.Prime] {Ω : Type} [Field Ω] [Algebra (O0 p) Ω]

theorem GlobalTheory.EdgeAlg.conj_mem_ggeo {σ h : Gal p Ω} (hh : h ∈ Ggeo p Ω) : σ * h * σ⁻¹ ∈ Ggeo p Ω := by sorry
