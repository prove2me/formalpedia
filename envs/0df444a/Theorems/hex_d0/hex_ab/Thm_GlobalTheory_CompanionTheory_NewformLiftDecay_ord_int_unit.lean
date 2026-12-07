-- Prove2me | Theorems.hex_d0.hex_ab.Thm_GlobalTheory_CompanionTheory_NewformLiftDecay_ord_int_unit
-- name    : GlobalTheory.CompanionTheory.NewformLiftDecay.ord_int_unit
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:13:18.270482+00:00
-- url     : https://prove2.me/theorems/d0abe808-4e73-57b2-9380-b147d50dc8a5
-- title:
--   Newform Lift Decay: ord int unit
-- statement:
--   The Newform Lift Decay construction uses the ord int unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftRapidDecay.lean#L32-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftRapidDecay.lean#L32-L40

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

theorem GlobalTheory.CompanionTheory.NewformLiftDecay.ord_int_unit (v : Pl) (e : (v.adicCompletionIntegers ℚ)ˣ) :
    ord (((e : v.adicCompletionIntegers ℚ) : v.adicCompletion ℚ) : Qv v) = 0 := by sorry
