-- Prove2me | Theorems.hex_b0.hex_81.Thm_PositivityTheory_ThKW_AutEtaA_sgOF_sgOF
-- name    : PositivityTheory.ThKW.AutEtaA.sgOF_sgOF
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T16:01:01.543459+00:00
-- url     : https://prove2.me/theorems/b0818460-f952-5e07-9e3c-9dfc5bb7029e
-- title:
--   Aut Eta A: sg OF sg OF
-- statement:
--   The Aut Eta A construction uses the sg OF sg OF property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/WeilPairs/AutEtaB.lean#L62-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/WeilPairs/AutEtaB.lean#L62-L63

import Definitions.hex_61.hex_39.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_AutEtaA
import Definitions.hex_47.hex_70.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SquareOfApproximation
import Definitions.hex_29.hex_d4.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_AutEtaB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix Topology Kronecker ComplexOrder Classical
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Matrix
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.LiftF Formalism.IndefR.DatumF MeasureTheory GlobalTheory.FinWeil GlobalTheory.FinLatF GlobalTheory.RealWeilF GlobalTheory.WeilPartsF
open PositivityTheory PositivityTheory.ThKW PositivityTheory.ThKW.AutEtaA
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E →ₐ[F] E}

theorem PositivityTheory.ThKW.AutEtaA.sgOF_sgOF (h : IsCMExt F E σ) (x : 𝓞 E) : sgOF σ (sgOF σ x) = x := by sorry
