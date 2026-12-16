-- Prove2me | Theorems.hex_62.hex_12.Thm_GlobalTheory_TraitRank_finrank_le_min_of_range
-- name    : GlobalTheory.TraitRank.finrank_le_min_of_range
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T17:58:08.197682+00:00
-- url     : https://prove2.me/theorems/6212883c-af49-57b1-9576-c625e6892a55
-- title:
--   Trait Rank: finrank le min of range
-- statement:
--   The Trait Rank construction uses the finrank le min of range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BlowupDivisorAmpleCriterion.lean#L62-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BlowupDivisorAmpleCriterion.lean#L62-L96

import Mathlib
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_f8.hex_80.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FormallyUnramifiedEtaleCompletion
import Definitions.hex_d5.hex_94.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_NonemptyFiniteRootsOfBimul
import Definitions.hex_92.hex_86.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlowupDivisorAmpleCriterion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef
noncomputable section
open GlobalTheory GlobalTheory.TraitRank

theorem GlobalTheory.TraitRank.finrank_le_min_of_range {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H}
    {l : Level H} {Xo : Moduli D l} {c : Coeff l} (Z : GMod Xo c) (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R]
    [IsNoetherianRing R] [CharZero R] (ξ : Sp R ⟶ Z.X) (t : SAB H (Sp R)) (m : SABMap t Z.t ξ)
    (P : PELUnif (maximalIdeal R) t) (hξ : Set.range (jK R ≫ ξ) ⊆ Set.range Z.j) :
    Module.finrank (𝓞 E) P.D.toPre.X ≤ min D.p D.q := by sorry
