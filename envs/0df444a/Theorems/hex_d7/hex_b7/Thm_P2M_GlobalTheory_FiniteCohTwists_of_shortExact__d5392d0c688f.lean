-- Prove2me | Theorems.hex_d7.hex_b7.Thm_P2M_GlobalTheory_FiniteCohTwists_of_shortExact__d5392d0c688f
-- name    : P2M_GlobalTheory_FiniteCohTwists_of_shortExact__d5392d0c688f
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T05:31:38.279588+00:00
-- url     : https://prove2.me/theorems/d7b73826-fce5-57ba-a43a-2a9cdc408723
-- title:
--   P2 M Global Theory Finite Coh Twists of short Exact  d5392d0c688f: P2 M Global Theory Finite Coh Twists of short Exact  d5392d0c688f
-- statement:
--   The P2 M Global Theory Finite Coh Twists of short Exact  d5392d0c688f construction uses the P2 M Global Theory Finite Coh Twists of short Exact  d5392d0c688f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/QuasicoherentCohomology/FiniteCohPushforwardIffOfIsClosedImmersion.lean#L495-L497
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/QuasicoherentCohomology/FiniteCohPushforwardIffOfIsClosedImmersion.lean#L495-L497

import Mathlib
import Definitions.hex_47.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_SumNegOnePowFinrankEqZero
import Definitions.hex_df.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_PushComparisonBijectiveOfIsClosedEmbedding
import Definitions.hex_87.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_SubsingletonOfSheafPullback
import Definitions.hex_b3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RestrictPullbackIsoHomAppPullbackSections
import Definitions.hex_e1.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_TopologicalKrullDimLeOfIrreducibleCloseds
import Definitions.hex_7b.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_PreservesFiniteColimitsTwistFunctor
import Definitions.hex_05.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsMvPolynomialOfIteratedBackwardDifferenceVa
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_a8.hex_97.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_FiniteCohPushforwardIffOfIsClosedImmersion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
universe v u
open GlobalTheory
open CechPic
variable {X Y : Scheme.{0}} (k : Type v) [Field k] [Algebra k Γ(X, ⊤)]
variable {F G : X.Modules} {M N : LB X}
variable {k}
open GlobalTheory.FiniteCohTwists
variable {S : ShortComplex X.Modules}

theorem P2M_GlobalTheory_FiniteCohTwists_of_shortExact__d5392d0c688f (hS : S.ShortExact) (h₂ : FiniteCohTwists k S.X₂)
    (h₃ : FiniteCohTwists k S.X₃) : FiniteCohTwists k S.X₁ := by sorry

alias «GlobalTheory».«FiniteCohTwists».«of_shortExact₁» := P2M_GlobalTheory_FiniteCohTwists_of_shortExact__d5392d0c688f
