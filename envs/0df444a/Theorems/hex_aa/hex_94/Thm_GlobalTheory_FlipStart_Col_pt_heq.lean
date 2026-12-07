-- Prove2me | Theorems.hex_aa.hex_94.Thm_GlobalTheory_FlipStart_Col_pt_heq
-- name    : GlobalTheory.FlipStart.Col.pt_heq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T13:30:41.405073+00:00
-- url     : https://prove2.me/theorems/aa94dc59-c019-5d43-b841-2b02592242f5
-- title:
--   Col: pt heq
-- statement:
--   The Col construction uses the pt heq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PathConvergenceDownChain.lean#L47-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PathConvergenceDownChain.lean#L47-L62

import Mathlib
import Definitions.hex_8a.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsChainPols
import Definitions.hex_c3.hex_27.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RangeSndRel
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_ef.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspAlongSmoothRows
import Definitions.hex_69.hex_84.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_ThetaIntegralsAgree
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_19.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsBplusNeZero
import Definitions.hex_bb.hex_04.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaKORatLeftAndEigenRight
import Definitions.hex_17.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LiftSchurMultiplierCompatibility
import Definitions.hex_30.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaIntegrandIntegrable
import Definitions.hex_42.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PathConvergenceDownChain
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.StdFrames GlobalTheory.RowClaim GlobalTheory.FlipRun
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
noncomputable section
open GlobalTheory GlobalTheory.FlipStart GlobalTheory.FlipStart.Col
variable {D : D7}

theorem GlobalTheory.FlipStart.Col.pt_heq {ψ ψ₀ : AddChar (AF D.host.F) ℂ} {θ θ₀ : InfFam D} (hψ : ψ = ψ₀) (hθ : θ = θ₀) {S S₀ T T₀ : HSp D} (hS : S = S₀)
    (hT : T = T₀)
    {a : D.what₂.Tau → Matrix (Fin S.rank) (Fin S.rank) ℂ} {a₀ : D.what₂.Tau → Matrix (Fin S₀.rank) (Fin S₀.rank) ℂ} (ha : HEq a a₀)
    {b : D.what₂.Tau → Matrix (Fin T.rank) (Fin T.rank) ℂ} {b₀ : D.what₂.Tau → Matrix (Fin T₀.rank) (Fin T₀.rank) ℂ} (hb : HEq b b₀)
    {c : D.what₂.Tau → Matrix (Fin S.rank) (Fin S.rank) ℂ} {c₀ : D.what₂.Tau → Matrix (Fin S₀.rank) (Fin S₀.rank) ℂ} (hc : HEq c c₀)
    {d : D.what₂.Tau → Matrix (Fin T.rank) (Fin T.rank) ℂ} {d₀ : D.what₂.Tau → Matrix (Fin T₀.rank) (Fin T₀.rank) ℂ} (hd : HEq d d₀)
    {f : WO S T → ℂ} {f₀ : WO S₀ T₀ → ℂ} (hf : HEq f f₀) {P : PolF D T.rank S.rank} {P₀ : PolF D T₀.rank S₀.rank} (hP : HEq P P₀) :
    HEq (pureTensorO ψ θ S T a b c d f P) (pureTensorO ψ₀ θ₀ S₀ T₀ a₀ b₀ c₀ d₀ f₀ P₀) := by sorry
