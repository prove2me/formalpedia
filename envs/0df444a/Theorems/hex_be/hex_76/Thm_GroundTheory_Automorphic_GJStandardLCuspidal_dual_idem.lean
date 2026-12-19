-- Prove2me | Theorems.hex_be.hex_76.Thm_GroundTheory_Automorphic_GJStandardLCuspidal_dual_idem
-- name    : GroundTheory.Automorphic.GJStandardLCuspidal.dual_idem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-19T00:29:58.543403+00:00
-- url     : https://prove2.me/theorems/be76f633-ce90-5e6d-8f3b-e411b511a415
-- title:
--   GJStandard LCuspidal: dual idem
-- statement:
--   The GJStandard LCuspidal construction uses the dual idem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJStandardLCuspidalGen.lean#L25-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJStandardLCuspidalGen.lean#L25-L30

import Mathlib
import Definitions.hex_4a.hex_ee.Def_GroundTheory_AutomorphicForms_GL2_GJStandardL
import Definitions.hex_52.hex_48.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_CuspidalRepBasic
import Definitions.hex_f2.hex_d5.Def_GroundTheory_AutomorphicForms_GL2Classical_HeckeSatakeRep
import Definitions.hex_d1.hex_0b.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLCuspidalGen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter NumberField IsDedekindDomain
open GroundTheory.Automorphic GroundTheory.Automorphic.HeckeAlgebra
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GJStandardLCuspidal
noncomputable section
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
  {K : Subgroup G} (hKc : IsCompact (K : Set G)) (hKo : IsOpen (K : Set G))
  {V : Type} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ G V}
include hKc hKo

theorem GroundTheory.Automorphic.GJStandardLCuspidal.dual_idem (L : Module.Dual ℂ V) (hL : ∀ k ∈ K, ∀ u, L (ρ k u) = L u) {u : V}
    (hu : u ∈ smoothVectors ρ) :
    L (heckeAct μ ρ (idem μ hKc hKo) u) = L u := by sorry
