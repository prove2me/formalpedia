-- Prove2me | Theorems.hex_d1.hex_d7.Thm_GlobalTheory_TraceDiagonal_RopG_eq_comp
-- name    : GlobalTheory.TraceDiagonal.RopG_eq_comp
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T09:25:53.775484+00:00
-- url     : https://prove2.me/theorems/d1d794ae-3d67-5746-b6aa-b3f2feb33559
-- title:
--   Trace Diagonal: Rop G eq comp
-- statement:
--   The Trace Diagonal construction uses the Rop G eq comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsCompOfIsTraceClass.lean#L538-L555
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsCompOfIsTraceClass.lean#L538-L555

import Mathlib
import Definitions.hex_29.hex_e3.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TraceKernelDecomposition
import Definitions.hex_66.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SetIntegralNormRmulLe
import Definitions.hex_3e.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegrableDescendOrbitSum
import Definitions.hex_52.hex_93.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KernelLocallyFiniteContinuous
import Definitions.hex_58.hex_83.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsCompOfIsTraceClass
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory ContinuousLinearMap Filter GlobalTheory.OpTrace GlobalTheory.AutomorphicL2Unitary GlobalTheory.Cusp GlobalTheory.IndefiniteRowSideFullHecke.TraceKernelDecomposition
open scoped InnerProductSpace Topology ComplexConjugate
open GlobalTheory GlobalTheory.TraceDiagonal
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta GlobalTheory.Mem.Th
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.TraceDiagonal.RopG_eq_comp {D : D7} {V : HSp D} {μ : Measure (GA D V)} [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    {f : GA D V → ℂ} (hf : Continuous f) (hc : HasCompactSupport f) (h : MapsIntoCusp V μ (starFn f)) :
    RopG V μ f = (L2cusp V μ).subtypeL ∘L RcuspOp V μ f ∘L (L2cusp V μ).orthogonalProjection := by sorry
