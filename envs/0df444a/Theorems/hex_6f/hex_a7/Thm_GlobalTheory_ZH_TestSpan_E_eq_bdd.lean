-- Prove2me | Theorems.hex_6f.hex_a7.Thm_GlobalTheory_ZH_TestSpan_E_eq_bdd
-- name    : GlobalTheory.ZH.TestSpan.E_eq_bdd
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T03:28:07.042037+00:00
-- url     : https://prove2.me/theorems/6fa7f11d-9bc0-5ec1-ab13-b669af54c889
-- title:
--   Test Span: E eq bdd
-- statement:
--   The Test Span construction uses the E eq bdd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/NormMulLeOfIrreducible.lean#L239-L295
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/NormMulLeOfIrreducible.lean#L239-L295

import Mathlib
import Definitions.hex_28.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsBasisLatticeNear
import Definitions.hex_9b.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AddHomExtSingle
import Definitions.hex_72.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsAdaptedBasisTestLattice
import Definitions.hex_16.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_BaseFacts
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_28.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NormMulLeOfIrreducible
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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH Classical
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.TestSpan
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {S : ThetaSys o Ω}
variable {p : ℕ} [Fact p.Prime] (y₀ : S.R →+* PadicAlgCl p)
variable {y₀} (τ : S.Test p y₀)

theorem GlobalTheory.ZH.TestSpan.E_eq_bdd [ArithBase o Ω] (φ : o →+* OO p) (hφ : ∀ a, (φ a : PadicAlgCl p) = y₀ (algebraMap o S.R a))
    (hev : ∀ a h : S.Gam, ∃ e : ℕ, ∀ i, ∑ n, algebraMap o Ω (S.ρ a n i) * S.ev h n =
      algebraMap o Ω (S.ζ ^ e) * S.ev (h + S.r • a) i)
    (hirr : ∀ (c : S.perp τ.yy.ker →+ ZMod S.N) (W : Submodule (kb p) (S.J → kb p)),
      (∀ v ∈ W, ((S.proj _ c).map fun a => IsLocalRing.residue (OO p) (φ a)).mulVec v = v) →
      (∀ h ∈ S.perp (S.perp τ.yy.ker), ∀ v ∈ W,
        ((S.ρ h).map fun a => IsLocalRing.residue (OO p) (φ a)).mulVec v ∈ W) →
      W = ⊥ ∨ ∀ v, ((S.proj _ c).map fun a => IsLocalRing.residue (OO p) (φ a)).mulVec v = v → v ∈ W) :
    τ.E = bdd y₀ τ.yy.ker τ.δ τ.δ_pos.le := by sorry
