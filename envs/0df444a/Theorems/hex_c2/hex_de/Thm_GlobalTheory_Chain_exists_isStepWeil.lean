-- Prove2me | Theorems.hex_c2.hex_de.Thm_GlobalTheory_Chain_exists_isStepWeil
-- name    : GlobalTheory.Chain.exists_isStepWeil
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T12:15:21.217797+00:00
-- url     : https://prove2.me/theorems/c2dec778-aed3-5ee3-96c6-ec23759aa478
-- title:
--   Chain: exists is Step Weil
-- statement:
--   The Chain construction uses the exists is Step Weil property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/TwistedInnerProducts/ExistsStdIsVacVec.lean#L59-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/TwistedInnerProducts/ExistsStdIsVacVec.lean#L59-L77

import Mathlib
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_47.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsCharFamIsVacVec
import Definitions.hex_bb.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__WeilRepresentationUnitaryPair_ea616377c41c0a47
import Definitions.hex_59.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DsExistsOfDiscreteSeriesExists_0140fb83f6ff0c4c
import Definitions.hex_1e.hex_b7.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasChr
import Definitions.hex_11.hex_03.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsStdIsVacVec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField
open GlobalTheory GlobalTheory.Chain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem GlobalTheory.Chain.exists_isStepWeil (hW : GlobalTheory.Published.WeilRepresentationUnitaryPair) (k : Fin D.R.m)
    (ψ : AddChar (AF D.host.F) ℂ) (hψ : IsStdChar D ψ (-1)) (V W : HSp D)
    (hV : V.rank % 2 = ((k : ℕ) + 1) % 2) (hW' : W.rank % 2 = (k : ℕ) % 2)
    (μ η : (AE D)ˣ →* Circle) (hμ : IsHeckeChar D μ) (hμe : ∀ τ, HasInfExp D μ τ (-(D.hc τ).e k)) (hμr : ResEta D μ 0)
    (hη : IsHeckeChar D η) (hηe : ∀ τ, HasInfExp D η τ (1 / 2)) (hηr : ResEta D η 1) :
    ∃ ω, IsStepWeil k ψ V W ω := by sorry
