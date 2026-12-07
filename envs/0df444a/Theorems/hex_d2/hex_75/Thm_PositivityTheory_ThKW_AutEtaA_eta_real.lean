-- Prove2me | Theorems.hex_d2.hex_75.Thm_PositivityTheory_ThKW_AutEtaA_eta_real
-- name    : PositivityTheory.ThKW.AutEtaA.eta_real
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:43:45.897514+00:00
-- url     : https://prove2.me/theorems/d275b0a8-e073-5361-a064-bdb81e96710a
-- title:
--   Aut Eta A: eta real
-- statement:
--   The Aut Eta A construction uses the eta real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/WeilPairs/AutEtaC.lean#L64-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/WeilPairs/AutEtaC.lean#L64-L81

import Definitions.hex_29.hex_d4.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_AutEtaB
import Definitions.hex_8f.hex_48.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_AutEtaC
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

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
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU
open Formalism.IndefR.LiftF Formalism.IndefR.DatumF MeasureTheory GlobalTheory.FinWeil GlobalTheory.FinLatF GlobalTheory.RealWeilF GlobalTheory.WeilPartsF
open PositivityTheory PositivityTheory.ThKW PositivityTheory.ThKW.AutEtaA
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem PositivityTheory.ThKW.AutEtaA.eta_real {B : Base F E} {η : (AEF F E)ˣ →* Circle} (h3 : HasExp B.emb η (fun _ => 1)) (t : (AEF F E)ˣ) :
    (η (GlobalTheory.InertTrivial.proj (rI F E) rI_idem t) : ℂ) =
      ∏ w, piInf (B.emb w) (t : AEF F E) / (‖piInf (B.emb w) (t : AEF F E)‖ : ℂ) := by sorry
