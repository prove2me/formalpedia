-- Prove2me | Theorems.hex_ba.hex_45.Thm_GroundTheory_Automorphic_GJMatrix_comp_perm_mem_schwartzBruhatPi
-- name    : GroundTheory.Automorphic.GJMatrix.comp_perm_mem_schwartzBruhatPi
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:18:34.448957+00:00
-- url     : https://prove2.me/theorems/ba453054-eabf-5af1-9f15-10d7cedf1934
-- title:
--   GJMatrix: comp perm mem schwartz Bruhat Pi
-- statement:
--   The GJMatrix construction uses the comp perm mem schwartz Bruhat Pi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJMatrixSchwartz.lean#L40-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJMatrixSchwartz.lean#L40-L65

import Mathlib
import Definitions.hex_f8.hex_71.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixAdelic
import Definitions.hex_bd.hex_4c.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixCoord
import Definitions.hex_17.hex_fd.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixLocal
import Definitions.hex_d3.hex_53.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixSchwartz
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GJMatrix
open GroundTheory.Global NumberField NumberField.mixedEmbedding MeasureTheory Matrix
open scoped NumberField.AdeleRing
noncomputable section
variable (K : Type*) [Field K] [NumberField K] (n : ℕ)
variable {K} {ι : Type*} [Fintype ι]

theorem GroundTheory.Automorphic.GJMatrix.comp_perm_mem_schwartzBruhatPi (σ : ι ≃ ι) {F : (ι → 𝔸[K]) → ℂ}
    (hF : F ∈ schwartzBruhatPi K ι) : (fun z ↦ F (fun i ↦ z (σ i))) ∈ schwartzBruhatPi K ι := by sorry
