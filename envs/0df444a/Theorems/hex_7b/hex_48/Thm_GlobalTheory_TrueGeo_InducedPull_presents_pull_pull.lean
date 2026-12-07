-- Prove2me | Theorems.hex_7b.hex_48.Thm_GlobalTheory_TrueGeo_InducedPull_presents_pull_pull
-- name    : GlobalTheory.TrueGeo.InducedPull.presents_pull_pull
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-07T18:39:10.700969+00:00
-- url     : https://prove2.me/theorems/7b48997c-2b76-5212-a11a-6548ac6e8a49
-- title:
--   Induced Pull: presents pull pull
-- statement:
--   The Induced Pull construction uses the presents pull pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/InducedMetricPullback.lean#L33-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/InducedMetricPullback.lean#L33-L51

import Mathlib
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_88.hex_13.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InducedMetricPullback
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972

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
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.ProjVar GlobalTheory.TrueGeo Formalism.BasicNotions
open GlobalTheory GlobalTheory.TrueGeo GlobalTheory.TrueGeo.InducedPull
variable {X X' Z : Scheme.{0}}

theorem GlobalTheory.TrueGeo.InducedPull.presents_pull_pull [IsIntegral Z] {B : LB X} (hB : B.IsLB) (a : X' ⟶ X) (b : Z ⟶ X')
    {D : CartierDiv Z} {r : (B.pull (b ≫ a)).ι → Z.functionFieldˣ} (hr : Presents D (B.pull (b ≫ a)) r) :
    Presents D ((B.pull a).pull b) fun i => r fun _ => i PUnit.unit PUnit.unit := by sorry
