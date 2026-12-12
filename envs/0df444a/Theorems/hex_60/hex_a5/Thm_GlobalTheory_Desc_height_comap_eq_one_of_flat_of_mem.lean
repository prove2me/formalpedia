-- Prove2me | Theorems.hex_60.hex_a5.Thm_GlobalTheory_Desc_height_comap_eq_one_of_flat_of_mem
-- name    : GlobalTheory.Desc.height_comap_eq_one_of_flat_of_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T12:17:58.866816+00:00
-- url     : https://prove2.me/theorems/60a5806d-27e1-5682-84c5-a40dd5bac650
-- title:
--   Desc: height comap eq one of flat of mem
-- statement:
--   The Desc construction uses the height comap eq one of flat of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RingHomCoeffSpanSetSectionsFlatBaseChangeNormal.lean#L14-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RingHomCoeffSpanSetSectionsFlatBaseChangeNormal.lean#L14-L29

import Mathlib
import Definitions.hex_94.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SubsetSpanBy
import Definitions.hex_1d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MemRangeOfForallHeightEqOneOfIsReflexive
import Definitions.hex_59.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanImageInterOfFlatLinearlyDisjointStatement
import Definitions.hex_6e.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemSpanImageOfForallHeightOneOverPrimeStatement
import Definitions.hex_ca.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingHomCoeffSpanSetSectionsFlatBaseChangeNormal
import Theorems.hex_c3.hex_5d.Thm_GlobalTheory_DiffVanish_comap
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_6e.hex_97.Thm_GlobalTheory_GenericFreeness_HasBasisAway_comap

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
open GlobalTheory GlobalTheory.Desc

theorem GlobalTheory.Desc.height_comap_eq_one_of_flat_of_mem {R R₁ : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [CommRing R₁] [IsNoetherianRing R₁] (ρ : R →+* R₁) (hρ : ρ.Flat) {f : R} (hf : f ≠ 0)
    (q : Ideal R₁) [q.IsPrime] (hq : q.height = 1) (hfq : ρ f ∈ q) : (q.comap ρ).height = 1 := by sorry
