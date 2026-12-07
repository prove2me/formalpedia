-- Prove2me | Theorems.hex_a3.hex_c7.Thm_GlobalTheory_TowerEmbRat_om_rat_right
-- name    : GlobalTheory.TowerEmbRat.om_rat_right
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:25:41.561956+00:00
-- url     : https://prove2.me/theorems/a3c72753-adff-5408-b326-90dc74b9ebe9
-- title:
--   Tower Emb Rat: om rat right
-- statement:
--   The Tower Emb Rat construction uses the om rat right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RationalUnitaryActsOnThetaRestrictionSmaller.lean#L25-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RationalUnitaryActsOnThetaRestrictionSmaller.lean#L25-L32

import Mathlib
import Definitions.hex_02.hex_89.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CompatibleThetaRestrictions
import Definitions.hex_58.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointIsotropicDecomposition
import Definitions.hex_c1.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittDecompSymplInclIsotropicInclAnisotropic
import Definitions.hex_5e.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisOApplyZero
import Definitions.hex_75.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaRestrictIsotropicQuotientWittTowerPropertie
import Definitions.hex_c1.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittDecompSymplInclIsotropicInclAnisotropic
import Definitions.hex_c7.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RationalUnitaryActsOnThetaRestrictionSmaller
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory NumberField Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.TowerEmbRat
open GlobalTheory.MixModel

theorem GlobalTheory.TowerEmbRat.om_rat_right {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D} {χS χT : (AE D)ˣ →* Circle}
    {om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)} (H : IsWeilDatumO ψ S T χS χT om) {γ : GA D S}
    (hγ : γ ∈ GQ S) {f : WO S T → ℂ} (hf : IsThetaFunO ψ S T f) (u : WO S T) :
    om (γ, 1) f u = f (u ⬝ mt S γ) := by sorry
