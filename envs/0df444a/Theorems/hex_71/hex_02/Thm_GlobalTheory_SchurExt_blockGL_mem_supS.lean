-- Prove2me | Theorems.hex_71.hex_02.Thm_GlobalTheory_SchurExt_blockGL_mem_supS
-- name    : GlobalTheory.SchurExt.blockGL_mem_supS
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T05:31:36.673849+00:00
-- url     : https://prove2.me/theorems/710298fc-7a12-539c-be56-ef12b3fcde5f
-- title:
--   Schur Ext: block GL mem sup S
-- statement:
--   The Schur Ext construction uses the block GL mem sup S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BlockDiagGLMemAdelicGLSupportedAtFinitePlaces.lean#L8-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BlockDiagGLMemAdelicGLSupportedAtFinitePlaces.lean#L8-L15

import Mathlib
import Definitions.hex_b9.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIdempotentElemIdemSf
import Definitions.hex_67.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlockDiagGLMemAdelicGLSupportedAtFinitePlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.SchurExt
open scoped ContDiff Topology
open GlobalTheory GlobalTheory.SchurExt

theorem GlobalTheory.SchurExt.blockGL_mem_supS : ∀ (E : Type) [Field E] [NumberField E] (m r : ℕ) (S : Finset (HeightOneSpectrum (𝓞 E))), ∀ h ∈ GlobalTheory.JSW.supS E (m + 1) S, GroundTheory.Automorphic.FourierWhittaker.blockGL (by omega : m + 1 ≤ m + r + 1 + 1) h ∈ GlobalTheory.JSW.supS E (m + r + 1 + 1) S := by sorry
