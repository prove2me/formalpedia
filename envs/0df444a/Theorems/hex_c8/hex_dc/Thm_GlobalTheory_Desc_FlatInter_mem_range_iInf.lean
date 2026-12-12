-- Prove2me | Theorems.hex_c8.hex_dc.Thm_GlobalTheory_Desc_FlatInter_mem_range_iInf
-- name    : GlobalTheory.Desc.FlatInter.mem_range_iInf
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T19:04:29.866035+00:00
-- url     : https://prove2.me/theorems/c8dcf945-dcca-5879-81b8-3f65bdcc02f0
-- title:
--   Flat Inter: mem range i Inf
-- statement:
--   The Flat Inter construction uses the mem range i Inf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpanIInterSubmodulesOfFlatBaseChange.lean#L24-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpanIInterSubmodulesOfFlatBaseChange.lean#L24-L48

import Mathlib
import Definitions.hex_94.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SubsetSpanBy
import Definitions.hex_6b.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanIInterSubmodulesOfFlatBaseChange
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
noncomputable section
open GlobalTheory GlobalTheory.Desc GlobalTheory.Desc.FlatInter

theorem GlobalTheory.Desc.FlatInter.mem_range_iInf {R K R₁ : Type} [CommRing R] [AddCommGroup K] [Module R K] [AddCommGroup R₁] [Module R R₁]
    [Module.Flat R R₁] {J : Type} [Finite J] (N : J → Submodule R K) (T : K ⊗[R] R₁)
    (hT : ∀ j, T ∈ LinearMap.range ((N j).subtype.rTensor R₁)) :
    T ∈ LinearMap.range ((⨅ j, N j).subtype.rTensor R₁) := by sorry
