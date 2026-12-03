-- Prove2me | Theorems.hex_62.hex_28.Thm_P2M_GlobalTheory_FiniteCoh_of_shortExact__42012e889211
-- name    : P2M_GlobalTheory_FiniteCoh_of_shortExact__42012e889211
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T05:31:06.234031+00:00
-- url     : https://prove2.me/theorems/6228e571-fa1f-5de2-a205-fa4c44539926
-- title:
--   P2 M Global Theory Finite Coh of short Exact  42012e889211: P2 M Global Theory Finite Coh of short Exact  42012e889211
-- statement:
--   The P2 M Global Theory Finite Coh of short Exact  42012e889211 construction uses the P2 M Global Theory Finite Coh of short Exact  42012e889211 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/QuasicoherentCohomology/FiniteCohPushforwardIffOfIsClosedImmersion.lean#L107-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/QuasicoherentCohomology/FiniteCohPushforwardIffOfIsClosedImmersion.lean#L107-L113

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
variable {X Y : Scheme.{u}} (k : Type v) [Field k] [Algebra k Γ(X, ⊤)]
variable {F G : X.Modules}
variable {k}
open GlobalTheory.FiniteCoh
variable {S : ShortComplex X.Modules}

theorem P2M_GlobalTheory_FiniteCoh_of_shortExact__42012e889211 (hS : S.ShortExact) (h₁ : FiniteCoh k S.X₁) (h₂ : FiniteCoh k S.X₂) :
    FiniteCoh k S.X₃ := by sorry

alias «GlobalTheory».«FiniteCoh».«of_shortExact₃» := P2M_GlobalTheory_FiniteCoh_of_shortExact__42012e889211
