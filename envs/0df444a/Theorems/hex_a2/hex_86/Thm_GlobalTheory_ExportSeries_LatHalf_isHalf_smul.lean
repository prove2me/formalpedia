-- Prove2me | Theorems.hex_a2.hex_86.Thm_GlobalTheory_ExportSeries_LatHalf_isHalf_smul
-- name    : GlobalTheory.ExportSeries.LatHalf.isHalf_smul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T15:07:28.954678+00:00
-- url     : https://prove2.me/theorems/a2866fae-c18c-507f-9f77-86f0a1baba34
-- title:
--   Lat Half: is Half smul
-- statement:
--   The Lat Half construction uses the is Half smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemSelfDualLatticeIffIntegralFrameMatricesHalf.lean#L101-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemSelfDualLatticeIffIntegralFrameMatricesHalf.lean#L101-L103

import Mathlib
import Definitions.hex_82.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ToUnitsCompToCircle
import Definitions.hex_ad.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaKernelOneClassEqClassicalShortSeries
import Definitions.hex_60.hex_79.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrameMatricesIntegralOfMemCompletedLatticeStatement
import Definitions.hex_f0.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemCompletedLatticeOfFrameMatrixIntegralStatement
import Definitions.hex_66.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeIsometrySignFirst
import Definitions.hex_21.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnivCoefNeZero
import Definitions.hex_c4.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinPartConjMem
import Definitions.hex_91.hex_01.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemSelfDualLatticeIffIntegralFrameMatricesHalf
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_f1.hex_34.Thm_GlobalTheory_SplitScalar_isHalf_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Complex MeasureTheory IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.AdTh GlobalTheory.ClsVal
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level Host
open GlobalTheory.SW hiding Level IsSB
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open scoped TensorProduct Classical ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open GlobalTheory GlobalTheory.ExportSeries GlobalTheory.ExportSeries.LatHalf
open GlobalTheory.ExportSeries
open Formalism.L2.DIV (Pl)
variable {D : D7}

theorem GlobalTheory.ExportSeries.LatHalf.isHalf_smul {m n : ℕ} {e : AE D} (he : e * e = e) (x : Mx D m n) : IsHalf e (e • x) := by sorry
