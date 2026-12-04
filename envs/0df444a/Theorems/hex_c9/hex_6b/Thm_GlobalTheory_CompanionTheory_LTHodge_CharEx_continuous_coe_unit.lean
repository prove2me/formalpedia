-- Prove2me | Theorems.hex_c9.hex_6b.Thm_GlobalTheory_CompanionTheory_LTHodge_CharEx_continuous_coe_unit
-- name    : GlobalTheory.CompanionTheory.LTHodge.CharEx.continuous_coe_unit
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T15:22:27.371658+00:00
-- url     : https://prove2.me/theorems/c96b54f7-a5cc-5ee3-8bde-e1154df23ee5
-- title:
--   Char Ex: continuous coe unit
-- statement:
--   The Char Ex construction uses the continuous coe unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ValuationLtOneOfEq.lean#L238-L240
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ValuationLtOneOfEq.lean#L238-L240

import Mathlib
import Definitions.hex_98.hex_bb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__HeckeLAdicCharacterDeRham_3b9264f2cb74b969
import Definitions.hex_20.hex_ed.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_DeRhamJacobian_IsdRJ
import Definitions.hex_2a.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HasPeriods
import Definitions.hex_33.hex_82.Def_GroundTheory_PAdicHodge_LocalBridge
import Definitions.hex_72.hex_f2.Def_GroundTheory_PAdicHodge_FieldOfNormsCyclBase
import Definitions.hex_77.hex_08.Def_GroundTheory_LocalFields_LubinTateLimitGalois
import Definitions.hex_c1.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemFiniteExtPadicRingOfIntegersIffNormLeOne
import Definitions.hex_cd.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ValuationLtOneOfEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc ValuativeRel GroundTheory.LocalField GroundTheory.LocalField.FormalGroup GroundTheory.PAdicHodge
open scoped GroundTheory.PAdicHodge.CyclNorms
set_option maxSynthPendingDepth 1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LTHodge GlobalTheory.CompanionTheory.LTHodge.CharEx
variable {l : ℕ} [Fact l.Prime]
attribute [local instance] GlobalTheory.CompanionTheory.LTHodge.CharEx.finDim
attribute [local instance] GlobalTheory.CompanionTheory.LTHodge.CharEx.valExt

theorem GlobalTheory.CompanionTheory.LTHodge.CharEx.continuous_coe_unit (K : FinExt l) :
    Continuous fun u : 𝒪[↥K.1]ˣ => (((u : 𝒪[↥K.1]) : ↥K.1) : Om l) := by sorry
