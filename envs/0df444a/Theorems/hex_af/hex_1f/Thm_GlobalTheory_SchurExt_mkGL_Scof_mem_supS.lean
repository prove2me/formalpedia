-- Prove2me | Theorems.hex_af.hex_1f.Thm_GlobalTheory_SchurExt_mkGL_Scof_mem_supS
-- name    : GlobalTheory.SchurExt.mkGL_Scof_mem_supS
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T05:31:14.370764+00:00
-- url     : https://prove2.me/theorems/af1fcd1b-b0c7-5544-be18-5df6bf6ca894
-- title:
--   Schur Ext: mk GL Scof mem sup S
-- statement:
--   The Schur Ext construction uses the mk GL Scof mem sup S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SchurComplementMemAdelicGLSupportedAtFinitePlace.lean#L36-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SchurComplementMemAdelicGLSupportedAtFinitePlace.lean#L36-L50

import Mathlib
import Definitions.hex_b9.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIdempotentElemIdemSf
import Definitions.hex_ae.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjLowUni
import Definitions.hex_bd.hex_92.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SchurComplementMemAdelicGLSupportedAtFinitePlace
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

theorem GlobalTheory.SchurExt.mkGL_Scof_mem_supS : ∀ (E : Type) [Field E] [NumberField E] (m r : ℕ) (S : Finset (HeightOneSpectrum (𝓞 E))) (x : GA E (m + r + 1 + 1)), x ∈ GlobalTheory.JSW.supS E (m + r + 1 + 1) S → IsUnit (Dof (x : Matrix (Fin (m + r + 1 + 1)) (Fin (m + r + 1 + 1)) (Ad E))).det → mkGL (Scof (x : Matrix (Fin (m + r + 1 + 1)) (Fin (m + r + 1 + 1)) (Ad E))) ∈ GlobalTheory.JSW.supS E (m + 1) S := by sorry
