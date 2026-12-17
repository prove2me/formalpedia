-- Prove2me | Theorems.hex_92.hex_b5.Thm_P2M_PositivityTheory_Rg_Rsw_Kplug_res_killed__bb2ddd1d4d7d
-- name    : P2M_PositivityTheory_Rg_Rsw_Kplug_res_killed__bb2ddd1d4d7d
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T06:02:02.303598+00:00
-- url     : https://prove2.me/theorems/92b5b2a2-b66f-50c4-9cae-31f6b9e7f937
-- title:
--   P2 M Positivity Theory Rg Rsw Kplug res killed  bb2ddd1d4d7d: P2 M Positivity Theory Rg Rsw Kplug res killed  bb2ddd1d4d7d
-- statement:
--   The P2 M Positivity Theory Rg Rsw Kplug res killed  bb2ddd1d4d7d construction uses the P2 M Positivity Theory Rg Rsw Kplug res killed  bb2ddd1d4d7d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/RegularisedSiegelWeil/ResidueVanishing/Development.lean#L37-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/RegularisedSiegelWeil/ResidueVanishing/Development.lean#L37-L38

import Definitions.hex_96.hex_1a.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ResidueVanishing_Leaves
import Definitions.hex_08.hex_9d.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ResidueVanishing_ContinuousInvariantCoefficients
import Definitions.hex_ef.hex_7f.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ResidueVanishing_Assembly
import Definitions.hex_b5.hex_9a.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ResidueVanishing_ThetaContinuation
import Definitions.hex_82.hex_d6.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ResidueVanishing_ContinuationPoleOrder
import Definitions.hex_90.hex_c6.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ResidueVanishing_LocalRepresentationSmoothness
import Mathlib
import Definitions.hex_6c.hex_e8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__SiegelEisensteinContinuationOfDoublingMethod_c7975a4d50dc59a4
import Definitions.hex_fb.hex_22.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ResidueVanishing_Development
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
open scoped ComplexConjugate Matrix NNReal
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Cusp GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalVolumeLift (FinPl RealMat Lat IsFockVec IsSphOff HidaSetting volQ)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero (ip delta swSec sZero IsKFinVec)
open GlobalTheory.Mem.Th (CptF)
open GlobalTheory.Core.Rk.IP
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Core.Rk.Exh GlobalTheory.RegSW
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.Kplug

theorem P2M_PositivityTheory_Rg_Rsw_Kplug_res_killed__bb2ddd1d4d7d : GlobalTheory.Published.SiegelEisensteinContinuation → PositivityTheory.Rg.Rsw.ResCore → ResidueVanishing := by sorry

alias «PositivityTheory».«Rg».«Rsw».«Kplug».«res_killed'» := P2M_PositivityTheory_Rg_Rsw_Kplug_res_killed__bb2ddd1d4d7d
