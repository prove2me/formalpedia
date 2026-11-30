-- Prove2me | Theorems.hex_a4.hex_b0.Thm_GlobalTheory_TrivLattice_nsmul_mem_of_le
-- name    : GlobalTheory.TrivLattice.nsmul_mem_of_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T05:11:58.598278+00:00
-- url     : https://prove2.me/theorems/a4b0f2e3-7ee9-5d05-87aa-d957b469a03e
-- title:
--   Triv Lattice: nsmul mem of le
-- statement:
--   The Triv Lattice construction uses the nsmul mem of le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/LatticeTrivialAtPrimeIndicesAndUnits.lean#L37-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/LatticeTrivialAtPrimeIndicesAndUnits.lean#L37-L40

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_24.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IndexRangeMatrix
import Definitions.hex_22.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_MemRangeOfIsIntegral
import Definitions.hex_79.hex_0a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_PlaceIdem
import Definitions.hex_70.hex_e8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_ChartValJ
import Definitions.hex_01.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_LatticeTrivialAtPrimeIndicesAndUnits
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt GlobalTheory.LatticeIndex
open GlobalTheory GlobalTheory.TrivLattice
variable {E : Type} [Field E] [NumberField E] {n : ℕ}

theorem GlobalTheory.TrivLattice.nsmul_mem_of_le {A B : Submodule (𝓞 E) (Fin n → E)} {k : ℕ} (h : Ideal.span {(k : 𝓞 E)} • A ≤ B)
    {v : Fin n → E} (hv : v ∈ A) : k • v ∈ B := by sorry
