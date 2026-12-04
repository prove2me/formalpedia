-- Prove2me | Theorems.hex_5e.hex_ba.Thm_GlobalTheory_T_tendsto_setIntegral_unramifiedOutsideOpenSubset
-- name    : GlobalTheory.T.tendsto_setIntegral_unramifiedOutsideOpenSubset
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T16:59:04.750065+00:00
-- url     : https://prove2.me/theorems/5ebad0b8-c489-50b3-8592-a73eeda059d1
-- title:
--   T: tendsto set Integral unramified Outside Open Subset
-- statement:
--   The T construction uses the tendsto set Integral unramified Outside Open Subset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/TendstoSetIntegralUnramifiedOutsideOpenSubsetStatement.lean#L14-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/TendstoSetIntegralUnramifiedOutsideOpenSubsetStatement.lean#L14-L15

import Mathlib
import Definitions.hex_e7.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TendstoSetIntegralUnramifiedOutsideOpenSubset
import Definitions.hex_1b.hex_df.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IntegrandSZero
import Definitions.hex_28.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TendstoSetIntegralUnramifiedOutsideOpenSubsetStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexConjugate Matrix NNReal
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Cusp GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalVolumeLift (FinPl RealMat Lat IsFockVec IsSphOff HidaSetting volQ)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero (ip delta swSec sZero IsKFinVec ThetaClause SectionClause CoefClause)
open GlobalTheory.Mem.Th (CptF)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Core.Rk.IP
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.tendsto_setIntegral_unramifiedOutsideOpenSubset : ∀ (D : D7) (A : HSp D) (L : Lat A), IsSelfDualC A L → ∀ (m : Measure (GA D A)) (F : GA D A → ℂ), Integrable F m → Filter.Tendsto (fun S : Finset (FinPl D) => ∫ g in openOff A L S, F g ∂m) Filter.atTop (nhds (∫ g, F g ∂m)) := by sorry
