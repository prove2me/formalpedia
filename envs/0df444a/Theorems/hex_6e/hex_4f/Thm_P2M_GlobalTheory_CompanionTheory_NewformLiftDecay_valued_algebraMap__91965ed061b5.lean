-- Prove2me | Theorems.hex_6e.hex_4f.Thm_P2M_GlobalTheory_CompanionTheory_NewformLiftDecay_valued_algebraMap__91965ed061b5
-- name    : P2M_GlobalTheory_CompanionTheory_NewformLiftDecay_valued_algebraMap__91965ed061b5
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:16:36.956166+00:00
-- url     : https://prove2.me/theorems/6e4fc160-d38a-58b0-8542-24893f035983
-- title:
--   P2 M Global Theory Companion Theory Newform Lift Decay valued algebra Map  91965ed061b5: P2 M Global Theory Companion Theory Newform Lift Decay valued algebra Map  91965ed061b5
-- statement:
--   The P2 M Global Theory Companion Theory Newform Lift Decay valued algebra Map  91965ed061b5 construction uses the P2 M Global Theory Companion Theory Newform Lift Decay valued algebra Map  91965ed061b5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftRapidDecay.lean#L18-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftRapidDecay.lean#L18-L23

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_55.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftRapidDecay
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
open GroundTheory.Automorphic.GodementSection (localChar adeleAt glAt)
open GroundTheory.Automorphic.GL2Classical
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open GroundTheory.Automorphic.AdelicGLn (integralFiniteGL FiniteAdelicGL prodEquiv)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate MatrixGroups ModularForm
open Ad3 Ad3.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NewformLiftDecay

theorem P2M_GlobalTheory_CompanionTheory_NewformLiftDecay_valued_algebraMap__91965ed061b5 {K : Type*} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) (z : K) :
    Valued.v (algebraMap K (v.adicCompletion K) z) = v.valuation K z := by sorry

alias «GlobalTheory».«CompanionTheory».«NewformLiftDecay».«valued_algebraMap'» := P2M_GlobalTheory_CompanionTheory_NewformLiftDecay_valued_algebraMap__91965ed061b5
