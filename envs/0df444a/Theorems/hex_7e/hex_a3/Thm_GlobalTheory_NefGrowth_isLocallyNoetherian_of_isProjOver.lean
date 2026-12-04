-- Prove2me | Theorems.hex_7e.hex_a3.Thm_GlobalTheory_NefGrowth_isLocallyNoetherian_of_isProjOver
-- name    : GlobalTheory.NefGrowth.isLocallyNoetherian_of_isProjOver
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T19:01:06.952798+00:00
-- url     : https://prove2.me/theorems/7ea3bf6c-d88a-5d64-b8cd-488b53577be6
-- title:
--   Nef Growth: is Locally Noetherian of is Proj Over
-- statement:
--   The Nef Growth construction uses the is Locally Noetherian of is Proj Over property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LineBundleGlobalSectionsDimNefPowTensorAmpleIsBi.lean#L19-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LineBundleGlobalSectionsDimNefPowTensorAmpleIsBi.lean#L19-L23

import Mathlib
import Definitions.hex_dd.hex_e0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsAlgClosedBaseChange_f3cff642965d7767
import Definitions.hex_aa.hex_50.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsFiniteSubsetNonzeroLocus
import Definitions.hex_71.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleGlobalSectionsDimNefPowTensorAmpleIsBi
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e7.hex_d0.Thm_P2M_UpperTheory_Reformulated_B_Qe3b_measurePreserving_swapPi__572dad87e320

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
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits Filter
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CechPic GlobalTheory.QCoh
open GlobalTheory GlobalTheory.NefGrowth
variable {k : Type} [Field k] {X : Scheme.{0}} [Algebra k Γ(X, ⊤)]

theorem GlobalTheory.NefGrowth.isLocallyNoetherian_of_isProjOver (hp : IsProjOver (strHom k X)) :
    IsLocallyNoetherian X := by sorry
