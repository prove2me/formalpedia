-- Prove2me | Theorems.hex_d6.hex_92.Thm_GlobalTheory_Mem_DerClosed_hasFDerivAt_diag
-- name    : GlobalTheory.Mem.DerClosed.hasFDerivAt_diag
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T09:05:35.932233+00:00
-- url     : https://prove2.me/theorems/d6920b97-92a4-57e3-9487-928e851267d5
-- title:
--   Der Closed: has FDeriv At diag
-- statement:
--   The Der Closed construction uses the has FDeriv At diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemSmoothFunctionsOfClosedRightDerivatives.lean#L18-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemSmoothFunctionsOfClosedRightDerivatives.lean#L18-L44

import Mathlib
import Definitions.hex_44.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOneP
import Definitions.hex_20.hex_32.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsSigmaList
import Definitions.hex_e8.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SmoothInExponentialCoordsIffFirstSecondKind
import Definitions.hex_79.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArchimedeanLiftUnitaryGroupProduct
import Definitions.hex_ea.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemSmoothFunctionsOfClosedRightDerivatives
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.DerClosed
open GlobalTheory.SmoothForms GlobalTheory.SmoothForms.SecondKind NormedSpace Filter Asymptotics
open scoped ContDiff Topology
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem GlobalTheory.Mem.DerClosed.hasFDerivAt_diag {f f' : P → ℝ → ℂ} {A : P →L[ℝ] ℂ} (l : P →L[ℝ] ℝ) (h1 : HasFDerivAt (fun p => f p 0) A 0)
    (h2 : ∀ p t, HasDerivAt (f p) (f' p t) t) (h3 : ContinuousAt (fun q : P × ℝ => f' q.1 q.2) (0, 0)) :
    HasFDerivAt (fun p => f p (l p)) (A + l.smulRight (f' 0 0)) 0 := by sorry
