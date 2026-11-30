-- Prove2me | Theorems.hex_7b.hex_b3.Thm_GlobalTheory_CompanionTheory_UnitNorm_adicComplete_intO
-- name    : GlobalTheory.CompanionTheory.UnitNorm.adicComplete_intO
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:17:36.033399+00:00
-- url     : https://prove2.me/theorems/7bb36366-62e7-4fe6-91fa-7d2254b81b96
-- title:
--   Unit Norm: adic Complete int O
-- statement:
--   The Unit Norm construction uses the adic Complete int O property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormMapIntegralProperty.lean#L183-L188
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormMapIntegralProperty.lean#L183-L188

import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_b6.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormMapIntegralProperty
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnitNorm
open PositivityTheory.Rg.Tf.Loc
noncomputable section

theorem GlobalTheory.CompanionTheory.UnitNorm.adicComplete_intO (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] :
    IsAdicComplete (IsLocalRing.maximalIdeal (intO k)) (intO k) := by sorry
