-- Prove2me | Theorems.hex_96.hex_d9.Thm_GlobalTheory_ZH_DualLattice_span_eq_span_minor
-- name    : GlobalTheory.ZH.DualLattice.span_eq_span_minor
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T11:17:09.158805+00:00
-- url     : https://prove2.me/theorems/96d9a160-7a48-47aa-b1f4-6b3fd2001eb5
-- title:
--   Dual Lattice: span eq span minor
-- statement:
--   The Dual Lattice construction uses the span eq span minor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/SpanEqSpanMinor.lean#L124-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/SpanEqSpanMinor.lean#L124-L165

import Mathlib
import Definitions.hex_3a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_InducedModelMorphismCompStructureMap
import Definitions.hex_eb.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SpanEqSpanMinor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open Matrix
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.DualLattice
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] (S : Subalgebra o Ω) {J : Type} [Fintype J]
variable [DecidableEq J]
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open Classical
open Matrix
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] (S : Subalgebra o Ω) {J : Type}
  [Fintype J]
variable [DecidableEq J]

theorem GlobalTheory.ZH.DualLattice.span_eq_span_minor {n : ℕ} (g : Fin n → J → Ω) (k : J → Fin n)
    (h0 : (Matrix.of fun i j => g (k i) j).det ≠ 0)
    (hd : ∀ l : J → Fin n, (Matrix.of fun i j => g (l i) j).det /
      (Matrix.of fun i j => g (k i) j).det ∈ S)
    {s t : Ω} (hs : s ≠ 0) (ht : t ≠ 0) (hst : s / t ∈ S) (hts : t / s ∈ S) :
    Submodule.span S (Set.range fun m j => g m j / s) =
      Submodule.span S (Set.range (t⁻¹ • Matrix.of fun i j => g (k i) j : Matrix J J Ω)) := by sorry
