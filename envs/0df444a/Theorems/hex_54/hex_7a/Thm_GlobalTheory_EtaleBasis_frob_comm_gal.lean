-- Prove2me | Theorems.hex_54.hex_7a.Thm_GlobalTheory_EtaleBasis_frob_comm_gal
-- name    : GlobalTheory.EtaleBasis.frob_comm_gal
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T02:50:50.886796+00:00
-- url     : https://prove2.me/theorems/547a6790-a52a-51f3-84ab-a77080a3cb3f
-- title:
--   Etale Basis: frob comm gal
-- statement:
--   The Etale Basis construction uses the frob comm gal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SpanRangeMap.lean#L159-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SpanRangeMap.lean#L159-L166

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_d3.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCyclotomicKernelFixedBasisWittTensorLatticStatement
import Definitions.hex_d8.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EtalePhiMatrixDecompletionToWachStatement
import Definitions.hex_0b.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanRangeMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL
open GlobalTheory GlobalTheory.EtaleBasis

theorem GlobalTheory.EtaleBasis.frob_comm_gal {l : ℕ} [Fact l.Prime] {P : LocPrime l} (AI : LocAinf l P) (LL : FinExt l) (g : GQ l)
    (x : RW LL) : φRW LL (AI.gRW LL g x) = AI.gRW LL g (φRW LL x) := by sorry
