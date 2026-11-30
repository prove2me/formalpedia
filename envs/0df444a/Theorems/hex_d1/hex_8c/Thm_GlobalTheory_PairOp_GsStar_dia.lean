-- Prove2me | Theorems.hex_d1.hex_8c.Thm_GlobalTheory_PairOp_GsStar_dia
-- name    : GlobalTheory.PairOp.GsStar_dia
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-24T18:39:59.862811+00:00
-- url     : https://prove2.me/theorems/d18ccb3c-86de-4e03-b1f9-38137fca2105
-- title:
--   Pair Op: Gs Star dia
-- statement:
--   The Pair Op construction uses the Gs Star dia property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PairOperatorStatement.lean#L186-L188
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PairOperatorStatement.lean#L186-L188

import Mathlib
import Definitions.hex_03.hex_4b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointOperatorIdentities
import Definitions.hex_12.hex_17.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsFFNeZeroThree
import Definitions.hex_df.hex_12.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PairOperatorStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix IsLocalRing
open GlobalTheory.LatPair GlobalTheory.SplitWeil GlobalTheory.IndefiniteRowSideFullHecke.AdjointOperatorIdentities
noncomputable section
open GlobalTheory GlobalTheory.PairOp
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : Type}
  {M : Type} [AddCommGroup M] [Module ℂ M]
variable (q : Unif k) (χ : AddChar 𝓀[k] ℂ)

theorem GlobalTheory.PairOp.GsStar_dia (c : 𝓀[k]ˣ) : (GsStar χ * dia c : Module.End ℂ (Form k n M)) = dia c * GsStar χ := by sorry
