-- Prove2me | Theorems.hex_68.hex_8e.Thm_GlobalTheory_InertFrameLoc_secW_piW
-- name    : GlobalTheory.InertFrameLoc.secW_piW
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:47:46.430566+00:00
-- url     : https://prove2.me/theorems/688e35ea-bd00-5161-b5b1-98d8377fc488
-- title:
--   Inert Frame Loc: sec W pi W
-- statement:
--   The Inert Frame Loc construction uses the sec W pi W property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsIntegralFramePointOfInertHalfLatticePoint.lean#L96-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsIntegralFramePointOfInertHalfLatticePoint.lean#L96-L100

import Mathlib
import Definitions.hex_e4.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SpanRhoTEqTop
import Definitions.hex_6e.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PiEqOfFinPart
import Definitions.hex_eb.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilDatumAtPlaceEqLatticeIntertwinerMulDetChar
import Definitions.hex_aa.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HyperspecialFixesAllChainVacuaAtInertPrime
import Definitions.hex_d0.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsIntegralFramePointOfInertHalfLatticePoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped TensorProduct InnerProductSpace ComplexConjugate
open GlobalTheory.ChainOnto GlobalTheory.LFun GlobalTheory.AdelicU GlobalTheory.PRep
open GlobalTheory.FinZeta (Gv embV Kv VacFin IsLocKer KerU)
open GlobalTheory.SphTheta (IsStd CayleyRule intMat liftPar)
open Formalism.UG (IsUnifV qV IsUnramInv GU KU IsInertAt Hecke IsCommensurated Tj SatU ordL Ov)
open Formalism.MainNotions.SchurIrreducible (IsSplit)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.InertFrameLoc
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 400000
open GlobalTheory GlobalTheory.InertFrameLoc
variable {D : D7} {v : HeightOneSpectrum (𝓞 D.host.F)} {w : HeightOneSpectrum (𝓞 D.host.E)}

theorem GlobalTheory.InertFrameLoc.secW_piW (hw : IsInertAt D.host.F D.host.E v w) (h : w.under (𝓞 D.host.F) = v) (a : AE D) :
    secW hw h (piW hw h a) = GlobalTheory.EmbChart.tensAt D.host.E v (compFin D.host.F D.host.E v a) := by sorry
