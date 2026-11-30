-- Prove2me | Theorems.hex_c6.hex_9d.Thm_P2M_GroundTheory_Automorphic_GJMatrix_trace_mul_eq_sum__de07b046f74c
-- name    : P2M_GroundTheory_Automorphic_GJMatrix_trace_mul_eq_sum__de07b046f74c
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T08:19:24.081467+00:00
-- url     : https://prove2.me/theorems/c69dc80d-f03f-5112-955e-0e3e8f0a5e7f
-- title:
--   P2 M Ground Theory Automorphic GJMatrix trace mul eq sum  de07b046f74c: P2 M Ground Theory Automorphic GJMatrix trace mul eq sum  de07b046f74c
-- statement:
--   The P2 M Ground Theory Automorphic GJMatrix trace mul eq sum  de07b046f74c construction uses the P2 M Ground Theory Automorphic GJMatrix trace mul eq sum  de07b046f74c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJMatrixSchwartz.lean#L31-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJMatrixSchwartz.lean#L31-L34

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

theorem P2M_GroundTheory_Automorphic_GJMatrix_trace_mul_eq_sum__de07b046f74c {R : Type*} [CommRing R] (x y : Matrix (Fin n) (Fin n) R) :
    trace (y * x) = ∑ p, matrixCoordT y p * matrixCoord x p := by sorry

alias «GroundTheory».«Automorphic».«GJMatrix».«trace_mul_eq_sum'» := P2M_GroundTheory_Automorphic_GJMatrix_trace_mul_eq_sum__de07b046f74c
