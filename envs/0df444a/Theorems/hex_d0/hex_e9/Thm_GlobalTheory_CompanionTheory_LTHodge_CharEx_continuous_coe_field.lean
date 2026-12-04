-- Prove2me | Theorems.hex_d0.hex_e9.Thm_GlobalTheory_CompanionTheory_LTHodge_CharEx_continuous_coe_field
-- name    : GlobalTheory.CompanionTheory.LTHodge.CharEx.continuous_coe_field
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T15:22:22.287068+00:00
-- url     : https://prove2.me/theorems/d0e953f1-ac36-528b-8567-bd6252f9bcfa
-- title:
--   Char Ex: continuous coe field
-- statement:
--   The Char Ex construction uses the continuous coe field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ValuationLtOneOfEq.lean#L235-L236
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ValuationLtOneOfEq.lean#L235-L236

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

theorem GlobalTheory.CompanionTheory.LTHodge.CharEx.continuous_coe_field (K : FinExt l) : Continuous (fun x : ↥K.1 => (x : Om l)) := by sorry
