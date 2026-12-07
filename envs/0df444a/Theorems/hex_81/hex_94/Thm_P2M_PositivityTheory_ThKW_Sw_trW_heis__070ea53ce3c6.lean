-- Prove2me | Theorems.hex_81.hex_94.Thm_P2M_PositivityTheory_ThKW_Sw_trW_heis__070ea53ce3c6
-- name    : P2M_PositivityTheory_ThKW_Sw_trW_heis__070ea53ce3c6
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T15:26:31.121465+00:00
-- url     : https://prove2.me/theorems/8194d131-3faf-5587-b2b4-71772e47621f
-- title:
--   P2 M Positivity Theory Th KW Sw tr W heis  070ea53ce3c6: P2 M Positivity Theory Th KW Sw tr W heis  070ea53ce3c6
-- statement:
--   The P2 M Positivity Theory Th KW Sw tr W heis  070ea53ce3c6 construction uses the P2 M Positivity Theory Th KW Sw tr W heis  070ea53ce3c6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/WeilPairs/ContinuousDualG.lean#L199-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/WeilPairs/ContinuousDualG.lean#L199-L203

import Mathlib
import Definitions.hex_86.hex_e8.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_WeilPairData_Imports
import Definitions.hex_6e.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaDistributionAutomorphySourceGroup
import Definitions.hex_37.hex_8a.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_LatH
import Definitions.hex_96.hex_f8.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_ContinuousDualG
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
open Formalism.IndefR.DatumF GlobalTheory.DualSwap
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable (σ : E →ₐ[F] E)
variable {nS nT : ℕ} {JS JS' : Matrix (Fin nS) (Fin nS) E} {JT JT' : Matrix (Fin nT) (Fin nT) E}
  (hS : JS'ᵀ * JS = 1) (hT : JT'ᵀ * JT = 1) (ξ₀ : E) (ψ : AddChar (AF F) ℂ)
include hS hT

theorem P2M_PositivityTheory_ThKW_Sw_trW_heis__070ea53ce3c6 (w : WOF F E nS nT) (f : WOF F E nS nT → ℂ) :
    trW (heisOF σ JS JT ξ₀ ψ w f) = heisOF σ JT' JS' ξ₀ ψ wᵀ (trW f) := by sorry

alias «PositivityTheory».«ThKW».«Sw».«trW_heis'» := P2M_PositivityTheory_ThKW_Sw_trW_heis__070ea53ce3c6
