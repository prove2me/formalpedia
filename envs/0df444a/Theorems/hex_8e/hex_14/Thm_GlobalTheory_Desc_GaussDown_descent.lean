-- Prove2me | Theorems.hex_8e.hex_14.Thm_GlobalTheory_Desc_GaussDown_descent
-- name    : GlobalTheory.Desc.GaussDown.descent
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T19:04:14.590339+00:00
-- url     : https://prove2.me/theorems/8e14dc30-2a12-5975-b008-12084ad1af9d
-- title:
--   Gauss Down: descent
-- statement:
--   The Gauss Down construction uses the descent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIndepDenom.lean#L10-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIndepDenom.lean#L10-L71

import Definitions.hex_94.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SubsetSpanBy
import Definitions.hex_0d.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIndepDenom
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
open GlobalTheory GlobalTheory.Desc GlobalTheory.Desc.GaussDown

theorem GlobalTheory.Desc.GaussDown.descent {R₁ E : Type} [CommRing R₁] [CommRing E] [IsLocalRing E] (a : R₁ →+* E) (ha : a.Flat)
    (q : Ideal R₁) (hq : ∀ t ∈ q, a t ∈ maximalIdeal E) {m J : ℕ} (p : Fin m → R₁) (g : Fin J → Fin m → R₁)
    (e : Fin J → E) (h : ∀ i, a (p i) = ∑ j, e j * a (g j i)) :
    ∃ s, s ∉ q ∧ ∃ r : Fin J → R₁, ∀ i, s * p i = ∑ j, r j * g j i := by sorry
