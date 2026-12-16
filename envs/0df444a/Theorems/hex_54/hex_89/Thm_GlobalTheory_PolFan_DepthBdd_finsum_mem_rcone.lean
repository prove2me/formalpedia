-- Prove2me | Theorems.hex_54.hex_89.Thm_GlobalTheory_PolFan_DepthBdd_finsum_mem_rcone
-- name    : GlobalTheory.PolFan.DepthBdd.finsum_mem_rcone
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T10:13:08.465332+00:00
-- url     : https://prove2.me/theorems/5489fcd9-6aeb-597d-b92d-6079c250bd97
-- title:
--   Depth Bdd: finsum mem rcone
-- statement:
--   The Depth Bdd construction uses the finsum mem rcone property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/StarDepthSetBddAboveOfUniqueCentre.lean#L63-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/StarDepthSetBddAboveOfUniqueCentre.lean#L63-L65

import Mathlib
import Definitions.hex_b8.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StarDepthToFunNonneg
import Definitions.hex_a7.hex_13.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StarDepthSetBddAboveOfUniqueCentre
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolCell
open GlobalTheory GlobalTheory.PolFan
open GlobalTheory.PolFan.DepthBdd
variable {O : Type} [CommRing O] {bar : O → O} {φ : InvFun O} {X : Type} [AddCommGroup X] [Module O X]
  [Module.Finite O X] {m m' : ℕ}

theorem GlobalTheory.PolFan.DepthBdd.finsum_mem_rcone {u : Fin m → LinearMap.BilinForm ℤ X} {ι : Type} (s : Finset ι)
    (f : ι → X →ₗ[ℤ] X →ₗ[ℤ] ℝ) (h : ∀ i ∈ s, f i ∈ rcone u) : ∑ i ∈ s, f i ∈ rcone u := by sorry
