-- Prove2me | Theorems.hex_68.hex_69.Thm_GlobalTheory_TgtCoreSplit_toEAf_pure
-- name    : GlobalTheory.TgtCoreSplit.toEAf_pure
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T17:58:28.669029+00:00
-- url     : https://prove2.me/theorems/6869c6d3-5ad9-5167-a671-7dc9cdf2e279
-- title:
--   Tgt Core Split: to EAf pure
-- statement:
--   The Tgt Core Split construction uses the to EAf pure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/BesselDepthLatticeCoreSplitsAlongTargetWitt.lean#L33-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/BesselDepthLatticeCoreSplitsAlongTargetWitt.lean#L33-L38

import Mathlib
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_ab.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GridLatticesCompactSelfDualSplittingStatement
import Definitions.hex_e4.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExtZeroIncZeroMemLattice
import Definitions.hex_0c.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TransportCorrectionCarriesColumnLatticeRowTrace
import Definitions.hex_e6.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsPointOfDecoratedLatticeUnique
import Definitions.hex_97.hex_08.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselDepthLatticeCoreSplitsAlongTargetWitt
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows GlobalTheory.Asc
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl (Lat idAt idOff intAt grpAt grpOff MxAt latV latA InK MonoAt OrthAt PrimAt ColsAt)
open scoped nonZeroDivisors ContDiff
open GlobalTheory.AscFin
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open GlobalTheory GlobalTheory.TgtCoreSplit
variable {D : D7}

theorem GlobalTheory.TgtCoreSplit.toEAf_pure (e : D.host.E) :
    toEAf D ((pairA D.host.F 0 1) ⊗ₜ[D.host.F] e) =
      Formalism.UG.inclE (F := D.host.F) (FiniteAdeleRing (𝓞 D.host.F) D.host.F) e := by sorry
