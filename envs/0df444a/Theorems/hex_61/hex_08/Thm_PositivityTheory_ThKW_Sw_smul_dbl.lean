-- Prove2me | Theorems.hex_61.hex_08.Thm_PositivityTheory_ThKW_Sw_smul_dbl
-- name    : PositivityTheory.ThKW.Sw.smul_dbl
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T15:29:51.151284+00:00
-- url     : https://prove2.me/theorems/610831d8-ef6f-525c-807a-c1486ea6ef4a
-- title:
--   Sw: smul dbl
-- statement:
--   The Sw construction uses the smul dbl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/WeilPairs/ContinuousDualG.lean#L97-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/WeilPairs/ContinuousDualG.lean#L97-L99

import Mathlib
import Definitions.hex_86.hex_e8.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_WeilPairData_Imports
import Definitions.hex_6e.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaDistributionAutomorphySourceGroup
import Definitions.hex_37.hex_8a.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_LatH
import Definitions.hex_96.hex_f8.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_ContinuousDualG
import Theorems.hex_2a.hex_66.Thm_GlobalTheory_Doubling_IsMaj_dbl

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
noncomputable section
open PositivityTheory PositivityTheory.ThKW PositivityTheory.ThKW.Sw
variable {R E : Type} [CommRing R] [CommRing E] [Algebra R E] (c : E →ₐ[R] E)
variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
variable [Invertible (2 : R)]
omit [Invertible (2 : R)] [Fintype α] [DecidableEq α]

theorem PositivityTheory.ThKW.Sw.smul_dbl {ξ ξ' : E} {J J' : Matrix α α E} (h : ξ • J = ξ' • J') :
    ξ • GlobalTheory.WeilM.dbl J = ξ' • GlobalTheory.WeilM.dbl J' := by sorry
