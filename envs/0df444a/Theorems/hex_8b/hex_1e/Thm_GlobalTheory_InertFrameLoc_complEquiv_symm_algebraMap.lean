-- Prove2me | Theorems.hex_8b.hex_1e.Thm_GlobalTheory_InertFrameLoc_complEquiv_symm_algebraMap
-- name    : GlobalTheory.InertFrameLoc.complEquiv_symm_algebraMap
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:47:22.457034+00:00
-- url     : https://prove2.me/theorems/8b1e4634-11c4-5960-9f6f-674084a6c0f3
-- title:
--   Inert Frame Loc: compl Equiv symm algebra Map
-- statement:
--   The Inert Frame Loc construction uses the compl Equiv symm algebra Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/InertPlaceLocalTraceCharacterConductorIntegers.lean#L94-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/InertPlaceLocalTraceCharacterConductorIntegers.lean#L94-L99

import Mathlib
import Definitions.hex_e4.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SpanRhoTEqTop
import Definitions.hex_6e.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PiEqOfFinPart
import Definitions.hex_eb.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilDatumAtPlaceEqLatticeIntertwinerMulDetChar
import Definitions.hex_e9.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_InertPlaceLocalTraceCharacterConductorIntegers
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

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
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open GlobalTheory GlobalTheory.InertFrameLoc
open GlobalTheory.EmbChart
variable {D : D7} {v : HeightOneSpectrum (𝓞 D.host.F)} {w : HeightOneSpectrum (𝓞 D.host.E)}

theorem GlobalTheory.InertFrameLoc.complEquiv_symm_algebraMap (hw : IsInertAt D.host.F D.host.E v w) (h : w.under (𝓞 D.host.F) = v)
    (x : D.host.E) : (GlobalTheory.LFun.InertChart.complEquiv hw h).symm (algebraMap D.host.E _ x) =
      (1 : Fv D.host.F v) ⊗ₜ[D.host.F] x := by sorry
