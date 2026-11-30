-- Prove2me | Theorems.hex_d4.hex_71.Thm_PositivityTheory_HtPt_Plen_length_places
-- name    : PositivityTheory.HtPt.Plen.length_places
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T00:17:07.265003+00:00
-- url     : https://prove2.me/theorems/d4718875-94dc-4096-937f-181b51ccfc9f
-- title:
--   Plen: length places
-- statement:
--   The Plen construction uses the length places property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/PlenPlaces.lean#L370-L495
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/PlenPlaces.lean#L370-L495

import Definitions.hex_28.hex_f2.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_IsMaximalOfNeBot
import Definitions.hex_35.hex_1f.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PFiniteBirationalLength
import Definitions.hex_a9.hex_1f.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_PlenPlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Plen
open GroundTheory.FunctionField IsLocalRing IsDedekindDomain GroundTheory.Heights₂.Heights
variable {k K : Type} [Field k] [Field K] [Algebra k K] [IsFunctionField k K]

theorem PositivityTheory.HtPt.Plen.length_places (A B : Type) [CommRing A] [IsDomain A] [Algebra k A] [Algebra A K]
    [IsScalarTower k A K] [IsLocalRing A] [IsNoetherianRing A] [IsFractionRing A K]
    [CommRing B] [IsDedekindDomain B] [Algebra A B] [Algebra B K] [IsScalarTower A B K]
    [IsFractionRing B K] [Algebra k B] [IsScalarTower k A B] [IsScalarTower k B K]
    [Module.Finite A B] (hA : ¬ IsField A) (f : A) (hf : f ≠ 0) :
    (((Module.length A (A ⧸ Ideal.span {f})).toNat * Module.finrank k (ResidueField A) : ℕ) : ℤ) =
      ∑ᶠ v ∈ {v : Place k K | (∀ a : A, v.valuation (algebraMap A K a) ≤ 1) ∧
        ∀ a ∈ maximalIdeal A, v.valuation (algebraMap A K a) < 1},
        (v.deg : ℤ) * v.ord (algebraMap A K f) := by sorry
