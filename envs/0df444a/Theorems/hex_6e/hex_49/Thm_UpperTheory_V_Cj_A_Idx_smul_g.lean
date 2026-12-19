-- Prove2me | Theorems.hex_6e.hex_49.Thm_UpperTheory_V_Cj_A_Idx_smul_g
-- name    : UpperTheory.V.Cj.A.Idx.smul_g
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-19T00:39:36.031181+00:00
-- url     : https://prove2.me/theorems/6e4932a5-9f21-5c53-ab84-486d567ea9f9
-- title:
--   Idx: smul g
-- statement:
--   The Idx construction uses the smul g property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ConjugateRepresentations/PartitionSolutions/SplitFacts.lean#L26-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ConjugateRepresentations/PartitionSolutions/SplitFacts.lean#L26-L26

import Definitions.hex_3d.hex_56.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_LieGeometryGrowth_PairFactsAlt
import Definitions.hex_42.hex_15.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_DifferentialTranslates_IntegralityGoodReduction
import Definitions.hex_99.hex_fa.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConjugateRepresentations_PartitionSolutions_SplitFacts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField GlobalTheory.CuspRep GlobalTheory.GKCoh UpperTheory.V.Af UpperTheory.V.Lit UpperTheory.V.Lit.Dr UpperTheory.V.Lit.Geo
open scoped ContDiff
open UpperTheory UpperTheory.V UpperTheory.V.Cj UpperTheory.V.Cj.A

theorem UpperTheory.V.Cj.A.Idx.smul_g {Γ J : Type} [Group Γ] (γ : Γ) (i : Idx Γ J) : (γ • i).g = γ * i.g := by sorry

attribute [defeq] UpperTheory.V.Cj.A.Idx.smul_g
