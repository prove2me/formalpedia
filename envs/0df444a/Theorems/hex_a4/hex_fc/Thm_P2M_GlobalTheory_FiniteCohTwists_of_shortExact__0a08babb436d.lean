-- Prove2me | Theorems.hex_a4.hex_fc.Thm_P2M_GlobalTheory_FiniteCohTwists_of_shortExact__0a08babb436d
-- name    : P2M_GlobalTheory_FiniteCohTwists_of_shortExact__0a08babb436d
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T05:31:18.263686+00:00
-- url     : https://prove2.me/theorems/a4fcd272-ab5e-52ad-90cc-3007a8048957
-- title:
--   P2 M Global Theory Finite Coh Twists of short Exact  0a08babb436d: P2 M Global Theory Finite Coh Twists of short Exact  0a08babb436d
-- statement:
--   The P2 M Global Theory Finite Coh Twists of short Exact  0a08babb436d construction uses the P2 M Global Theory Finite Coh Twists of short Exact  0a08babb436d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/QuasicoherentCohomology/FiniteCohPushforwardIffOfIsClosedImmersion.lean#L491-L493
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/QuasicoherentCohomology/FiniteCohPushforwardIffOfIsClosedImmersion.lean#L491-L493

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

theorem P2M_GlobalTheory_FiniteCohTwists_of_shortExact__0a08babb436d (hS : S.ShortExact) (h₁ : FiniteCohTwists k S.X₁)
    (h₂ : FiniteCohTwists k S.X₂) : FiniteCohTwists k S.X₃ := by sorry

alias «GlobalTheory».«FiniteCohTwists».«of_shortExact₃» := P2M_GlobalTheory_FiniteCohTwists_of_shortExact__0a08babb436d
