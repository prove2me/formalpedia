-- Prove2me | Theorems.hex_c1.hex_f1.Thm_GlobalTheory_Desc_FlatLinDisj_linDisj_of_flat
-- name    : GlobalTheory.Desc.FlatLinDisj.linDisj_of_flat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T18:58:32.221264+00:00
-- url     : https://prove2.me/theorems/c1f1fb98-785b-5f4e-80f9-825e7d44b59a
-- title:
--   Flat Lin Disj: lin Disj of flat
-- statement:
--   The Flat Lin Disj construction uses the lin Disj of flat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LinearlyDisjointOfFlatBaseChangeEmbeds.lean#L11-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LinearlyDisjointOfFlatBaseChangeEmbeds.lean#L11-L36

import Definitions.hex_94.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SubsetSpanBy
import Definitions.hex_01.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearlyDisjointOfFlatBaseChangeEmbeds
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef
open scoped CategoryTheory.Obj
open GlobalTheory.Desc
open TensorProduct
open GlobalTheory GlobalTheory.Desc GlobalTheory.Desc.FlatLinDisj

theorem GlobalTheory.Desc.FlatLinDisj.linDisj_of_flat (R R₁ K L : Type) [CommRing R] [CommRing R₁] [CommRing K] [CommRing L] [Algebra R R₁]
    [Algebra R K] [Module.Flat R R₁] (θ : K →+* L) (c : R₁ →+* L)
    (h : ∀ (n : ℕ) (u : Fin n → K) (r : Fin n → R₁), ∑ j, c (r j) * θ (u j) = 0 → ∑ j, u j ⊗ₜ[R] r j = 0) :
    LinDisj (algebraMap R K) c θ := by sorry
