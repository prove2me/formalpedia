-- Prove2me | Theorems.hex_cf.hex_6b.Thm_GlobalTheory_SchurExt_schur_mul_conjLowUni
-- name    : GlobalTheory.SchurExt.schur_mul_conjLowUni
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T05:32:35.816087+00:00
-- url     : https://prove2.me/theorems/cf6b42a0-f00d-59e7-8ca7-357d705afd68
-- title:
--   Schur Ext: schur mul conj Low Uni
-- statement:
--   The Schur Ext construction uses the schur mul conj Low Uni property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/StableHopfOrderSubgroupColength.lean#L16-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/StableHopfOrderSubgroupColength.lean#L16-L84

import Mathlib
import Definitions.hex_b9.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIdempotentElemIdemSf
import Definitions.hex_ae.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjLowUni
import Definitions.hex_6e.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_StableHopfOrderSubgroupColength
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
open Matrix

theorem GlobalTheory.SchurExt.schur_mul_conjLowUni : ∀ (R : Type) [CommRing R] (m r : ℕ) (g k : Matrix (Fin (m + r + 1 + 1)) (Fin (m + r + 1 + 1)) R), IsUnit (Dof g).det → IsUnit (Dof (conjLowUni (Yof g) k)).det → IsUnit (Dof (g * k)).det ∧ Dof (g * k) = Dof g * Dof (conjLowUni (Yof g) k) ∧ Yof (g * k) = Yof g + Yof (conjLowUni (Yof g) k) ∧ Scof (g * k) = Scof g * Scof (conjLowUni (Yof g) k) ∧ Xof (g * k) = Xof g + Scof g * Xof (conjLowUni (Yof g) k) * (Dof g)⁻¹ := by sorry
