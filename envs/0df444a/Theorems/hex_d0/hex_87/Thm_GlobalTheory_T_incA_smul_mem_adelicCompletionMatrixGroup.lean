-- Prove2me | Theorems.hex_d0.hex_87.Thm_GlobalTheory_T_incA_smul_mem_adelicCompletionMatrixGroup
-- name    : GlobalTheory.T.incA_smul_mem_adelicCompletionMatrixGroup
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:34:17.863037+00:00
-- url     : https://prove2.me/theorems/d087b8e5-d73c-5118-8248-ebf9825f4856
-- title:
--   T: inc A smul mem adelic Completion Matrix Group
-- statement:
--   The T construction uses the inc A smul mem adelic Completion Matrix Group property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IncASmulMemAdelicCompletionMatrixGroupStatement.lean#L14-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IncASmulMemAdelicCompletionMatrixGroupStatement.lean#L14-L15

import Mathlib
import Definitions.hex_3e.hex_64.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IncASmulMemAdelicCompletionMatrixGroup
import Mathlib
import Definitions.hex_5c.hex_da.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RedMFrMapAdjZero
import Definitions.hex_b6.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IncASmulMemAdelicCompletionMatrixGroupStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker GlobalTheory.AdSpan
open GlobalTheory.SW hiding Level
open scoped TensorProduct ComplexConjugate Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.LiftLevel
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.incA_smul_mem_adelicCompletionMatrixGroup : ∀ (D : D7) (S T : HSp D) (Λ : Lt D.host.E S.rank) (L1 L2 : Lt D.host.E T.rank) (c : D.host.E), (∀ v ∈ L1, c • v ∈ L2) → ∀ u ∈ hatA S T (tens Λ L1), incA D c • u ∈ hatA S T (tens Λ L2) := by sorry
