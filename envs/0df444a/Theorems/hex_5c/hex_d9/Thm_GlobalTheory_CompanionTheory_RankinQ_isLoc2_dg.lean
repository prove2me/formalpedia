-- Prove2me | Theorems.hex_5c.hex_d9.Thm_GlobalTheory_CompanionTheory_RankinQ_isLoc2_dg
-- name    : GlobalTheory.CompanionTheory.RankinQ.isLoc2_dg
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:15:28.39034+00:00
-- url     : https://prove2.me/theorems/5cd9cb17-a2b9-517f-8a27-312397193764
-- title:
--   Rankin Q: is Loc2 dg
-- statement:
--   The Rankin Q construction uses the is Loc2 dg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GlobalRankinSelbergBasicFacts.lean#L166-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GlobalRankinSelbergBasicFacts.lean#L166-L177

import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_79.hex_91.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrdUniformizerEqOne
import Definitions.hex_89.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GlobalRankinSelbergBasicFacts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar adeleAt glAt restrictedTensor2 godementSection archSection partialLFunction modPow)
open GroundTheory.Automorphic.GL2Classical (realEmb realPart Gamma0Level archLift)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate SchwartzMap Classical
open Ad3 Ad3.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinQ

theorem GlobalTheory.CompanionTheory.RankinQ.isLoc2_dg (v : Pl) (a d : (Qv v)ˣ) :
    IsLoc2 v (dg2 a d) (dg2 (IdeleGroup.finiteEmbedding v a) (IdeleGroup.finiteEmbedding v d)) := by sorry
