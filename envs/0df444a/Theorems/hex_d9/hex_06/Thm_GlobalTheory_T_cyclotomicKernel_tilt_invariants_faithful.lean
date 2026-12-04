-- Prove2me | Theorems.hex_d9.hex_06.Thm_GlobalTheory_T_cyclotomicKernel_tilt_invariants_faithful
-- name    : GlobalTheory.T.cyclotomicKernel_tilt_invariants_faithful
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T04:28:03.924168+00:00
-- url     : https://prove2.me/theorems/d906b416-dd97-5821-8bab-9b4e6133b827
-- title:
--   T: cyclotomic Kernel tilt invariants faithful
-- statement:
--   The T construction uses the cyclotomic Kernel tilt invariants faithful property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CyclotomicKernelTiltInvariantsFaithfulStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CyclotomicKernelTiltInvariantsFaithfulStatement.lean#L7-L8

import Mathlib
import Definitions.hex_da.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicKernelTiltInvariantsFaithful
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_5b.hex_99.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicKernelTiltInvariantsFaithfulStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.cyclotomicKernel_tilt_invariants_faithful : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P), FaithH AI := by sorry
