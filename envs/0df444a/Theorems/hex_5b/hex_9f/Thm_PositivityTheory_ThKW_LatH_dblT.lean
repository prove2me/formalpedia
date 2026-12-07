-- Prove2me | Theorems.hex_5b.hex_9f.Thm_PositivityTheory_ThKW_LatH_dblT
-- name    : PositivityTheory.ThKW.LatH.dblT
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T15:30:00.254991+00:00
-- url     : https://prove2.me/theorems/5b9f44cf-7be1-5d3b-8590-91e99b7f40db
-- title:
--   Lat H: dbl T
-- statement:
--   The Lat H construction uses the dbl T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/WeilPairs/RowsStackRight.lean#L208-L233
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/WeilPairs/RowsStackRight.lean#L208-L233

import Definitions.hex_37.hex_8a.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_LatH
import Definitions.hex_8d.hex_8a.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_WeilPairData_ImportsAlt
import Definitions.hex_06.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsDualFamilySelfDualHermitianSpace
import Definitions.hex_1e.hex_dd.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_RowsStackRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.IndefR.DatumF GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.WeilM
open PositivityTheory PositivityTheory.ThKW
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {nS nT : ℕ} {JS : Matrix (Fin nS) (Fin nS) E} {JT : Matrix (Fin nT) (Fin nT) E} {ξ₀ : E}

theorem PositivityTheory.ThKW.LatH.dblT (h : LatH σ JS JT ξ₀) : LatH σ JS (GlobalTheory.WeilSchrodinger.DblTargetF.dblG JT) ξ₀ := by sorry
