-- Prove2me | Theorems.hex_7b.hex_12.Thm_PositivityTheory_ThKW_AutEtaA_ev_fin
-- name    : PositivityTheory.ThKW.AutEtaA.ev_fin
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:28:38.242605+00:00
-- url     : https://prove2.me/theorems/7b123f6b-71d1-532e-9fce-b257a0c5bc58
-- title:
--   Aut Eta A: ev fin
-- statement:
--   The Aut Eta A construction uses the ev fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/WeilPairs/AutEtaC.lean#L41-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/WeilPairs/AutEtaC.lean#L41-L44

import Definitions.hex_29.hex_d4.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_AutEtaB
import Definitions.hex_8f.hex_48.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_AutEtaC
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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

theorem PositivityTheory.ThKW.AutEtaA.ev_fin (Q : HeightOneSpectrum (𝓞 E)) (ι : Af F) :
    ev F E Q (algebraMap (AF F) (AEF F E) (pairA F 0 ι)) = complMap rfl (evalV F (Q.under (𝓞 F)) ι) := by sorry
