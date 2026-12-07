-- Prove2me | Theorems.hex_91.hex_9a.Thm_GlobalTheory_InertFrameLoc_latO_frame_int
-- name    : GlobalTheory.InertFrameLoc.latO_frame_int
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:46:35.458376+00:00
-- url     : https://prove2.me/theorems/919a1c03-a5c3-5c66-856b-25e39c481d9c
-- title:
--   Inert Frame Loc: lat O frame int
-- statement:
--   The Inert Frame Loc construction uses the lat O frame int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsIntegralFramePointOfInertHalfLatticePoint.lean#L112-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsIntegralFramePointOfInertHalfLatticePoint.lean#L112-L161

import Mathlib
import Definitions.hex_e4.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SpanRhoTEqTop
import Definitions.hex_6e.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PiEqOfFinPart
import Definitions.hex_eb.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilDatumAtPlaceEqLatticeIntertwinerMulDetChar
import Definitions.hex_aa.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HyperspecialFixesAllChainVacuaAtInertPrime
import Definitions.hex_d0.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsIntegralFramePointOfInertHalfLatticePoint
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map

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

theorem GlobalTheory.InertFrameLoc.latO_frame_int (hw : IsInertAt D.host.F D.host.E v w) (h : w.under (𝓞 D.host.F) = v) {S T : HSp D}
    {k : w.adicCompletion D.host.E} {aS : GL (Fin S.rank) (w.adicCompletion D.host.E)}
    {aT : GL (Fin T.rank) (w.adicCompletion D.host.E)} (hk : GlobalTheory.InertLoc.IsGen D w k)
    (haS : IsFrameAt w (frameLat S) aS) (haT : IsFrameAt w (frameLat T) aT) {u : WO S T}
    (hu : u ∈ latO S T (L0c D S) (L0c D T) (fun _ => True)) (i : Fin T.rank) (j : Fin S.rank) :
    (k⁻¹ • ((aT⁻¹).1 * u.map (piW hw h) * aS.1)) i j ∈ Formalism.UG.intL (w.adicCompletion D.host.E) := by sorry
