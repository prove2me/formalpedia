-- Prove2me | Theorems.hex_84.hex_f7.Thm_UpperTheory_Lit_Full_EmbR_exists_emb
-- name    : UpperTheory.Lit.Full.EmbR.exists_emb
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T20:47:20.028797+00:00
-- url     : https://prove2.me/theorems/84f76633-ef2e-5436-8b87-d66d5bda308f
-- title:
--   Emb R: exists emb
-- statement:
--   The Emb R construction uses the exists emb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/GeneralLinearGroups/ExistsNeOfNeBot.lean#L236-L288
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/GeneralLinearGroups/ExistsNeOfNeBot.lean#L236-L288

import Mathlib
import Definitions.hex_3b.hex_85.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_GeneralLinearGroups_FirstIn
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_ce.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LanglandsDistinctCuspidalPairEmbedding
import Definitions.hex_1d.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalMultiplicityProductZero
import Definitions.hex_19.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsEmbeddingParIndOfJacquetNontrivial
import Definitions.hex_71.hex_22.Def_GroundTheory_AutomorphicForms_CuspidalSplittingIsotypic
import Definitions.hex_01.hex_49.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_GeneralLinearGroups_ExistsNeOfNeBot
import Theorems.hex_5f.hex_f3.Thm_GlobalTheory_DefLift_AllPlus_jm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult UpperTheory.Lit.Cas UpperTheory.Lit.Red
open UpperTheory UpperTheory.Lit UpperTheory.Lit.Full UpperTheory.Lit.Full.EmbR
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
set_option maxHeartbeats 1600000

theorem UpperTheory.Lit.Full.EmbR.exists_emb (hG : GlobalTheory.Published.GeometricLemma) (hBZ : GlobalTheory.Published.BernsteinZelevinskyFiniteness) (x : IrrGL k)
    {h : ℕ} (q : Fin h → IrrGL k) (hq : ∑ a, (q a).1 = x.1) (c : Fin h) (hc : (q c).IsCusp)
    (hj : jm q hq x.rep ≠ 0) :
    ∃ (r : Fin h → IrrGL k) (hr : ∑ a, (r a).1 = x.1) (f : x.rep.IntertwiningMap (prodIrr r hr)),
      r c = q c ∧ Function.Injective f := by sorry
