-- Prove2me | Theorems.hex_b6.hex_a9.Thm_GlobalTheory_PlaceInt_mem_range_of_invariant
-- name    : GlobalTheory.PlaceInt.mem_range_of_invariant
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T08:52:35.404598+00:00
-- url     : https://prove2.me/theorems/b6a9feed-2860-44db-af33-e27e5e1fd20b
-- title:
--   Place Int: mem range of invariant
-- statement:
--   The Place Int construction uses the mem range of invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/FormalSeriesDescendsOfSplitKernelInvariant.lean#L20-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/FormalSeriesDescendsOfSplitKernelInvariant.lean#L20-L63

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_f5.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsPowSpanXLeSpanFormalModuleMatrixStatement
import Definitions.hex_d2.hex_21.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_MvPowerSeriesSubstConstTermsLocalAlgHomSpec
import Definitions.hex_a7.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsFiniteBasisPowerSeriesSubstFiniteColength
import Definitions.hex_0e.hex_08.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_InvariantsAndTraceFiniteFreeDomainEndomorphisms
import Definitions.hex_36.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FormalMatrixKernelFiniteNcardEqRankStatement
import Definitions.hex_0e.hex_51.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FormalModuleMatrixApplyPointsActionLawsStatement
import Definitions.hex_69.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FormalGroupTranslateAutomorphismAndMatrixKernelStatement
import Definitions.hex_f2.hex_96.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FormalSeriesDescendsOfSplitKernelInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
open GlobalTheory GlobalTheory.PlaceInt

theorem GlobalTheory.PlaceInt.mem_range_of_invariant (A R : Type) [CommRing A] [IsDomain A] [CommRing R] [IsDomain R] (Φ : A →+* R)
    (r : ℕ) (b : Fin r → R) (hb : ∀ f, ∃! cf : Fin r → A, f = ∑ i, Φ (cf i) * b i)
    {J : Type} (S : Set J) (hS : S.Finite) (hc : S.ncard = r) (g : J → R → R)
    (hg : ∀ α ∈ S, ∃ ψ : R →+* R, ∀ f, g α f = ψ f) (hfix : ∀ α ∈ S, ∀ a, g α (Φ a) = Φ a)
    (hinj : ∀ α ∈ S, ∀ β ∈ S, (∀ f, g α f = g β f) → α = β) (x : R) (hx : ∀ α ∈ S, g α x = x) :
    ∃ a, x = Φ a := by sorry
