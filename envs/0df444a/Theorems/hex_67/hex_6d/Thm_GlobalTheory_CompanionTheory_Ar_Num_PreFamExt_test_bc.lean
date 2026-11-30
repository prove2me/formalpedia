-- Prove2me | Theorems.hex_67.hex_6d.Thm_GlobalTheory_CompanionTheory_Ar_Num_PreFamExt_test_bc
-- name    : GlobalTheory.CompanionTheory.Ar.Num.PreFamExt.test_bc
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:08:58.289355+00:00
-- url     : https://prove2.me/theorems/676decf9-b2c0-5942-a9c6-10f3d9086de0
-- title:
--   Pre Fam Ext: test bc
-- statement:
--   The Pre Fam Ext construction uses the test bc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ModelDescentGenericFibre.lean#L295-L340
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ModelDescentGenericFibre.lean#L295-L340

import Mathlib
import Definitions.hex_2e.hex_4d.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsPreFamilyOfLatticeFamilyTwo
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_42.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LatticeBaseChangeLargerRingHoldsStatement
import Definitions.hex_98.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TeichmullerLiftOfEmbedding
import Definitions.hex_bd.hex_80.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MemSpanOverOfMem
import Definitions.hex_90.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ModelDescentGenericFibre
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal segreVec IsFlagFrame IsFlagPair SameGenericFibre IsModelOver divCycle)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg fnField)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.PreFamExt
open GlobalTheory.CompanionTheory.Ar.Num.LocFreeBC
variable {O O' Ω Ω' : Type} [CommRing O] [CommRing O'] [Field Ω] [Field Ω'] [Algebra O O'] [Algebra O Ω]
  [Algebra Ω Ω'] [Algebra O' Ω'] [Algebra O Ω'] [IsScalarTower O O' Ω'] [IsScalarTower O Ω Ω']
  {F : Type} [Field F] [Fintype F] {n : ℕ} {Sg : Type} {r s : Sg → ℕ}

theorem GlobalTheory.CompanionTheory.Ar.Num.PreFamExt.test_bc [IsLocalRing O] [IsDomain O'] [IsDiscreteValuationRing O'] [IsLocalHom (algebraMap O O')]
    (D : LieLatticeData Ω F n Sg r s) (R : Subalgebra O Ω) (R' : Subalgebra O' Ω')
    (hR : ∀ a ∈ R, algebraMap Ω Ω' a ∈ R') {p : ℕ} (hp0' : (p : O') ≠ 0) (hpn' : ¬ IsUnit (p : O'))
    (σ : Sg → F →+* IsLocalRing.ResidueField O) (χ₀ : Sg → F →*₀ O')
    (hχ₀ : ∀ τ a, IsLocalRing.residue O' (χ₀ τ a) =
      ((IsLocalRing.ResidueField.map (algebraMap O O')).comp (σ τ)) a) (φ : Equiv.Perm Sg) (w : O)
    (H : ∀ (C : Type) [Field C] [Algebra O C] [Algebra Ω C] [IsScalarTower O Ω C]
      (RC : Subalgebra O C), IsTestPt p R RC → ∀ χ : Sg → F →*₀ C,
      (∀ τ a (o : O), IsLocalRing.residue O o = σ τ a →
        χ τ a - algebraMap O C o ∈ RC ∧ ∀ u ∈ RC, u * (χ τ a - algebraMap O C o) ≠ 1) →
      (D.bc RC).Facts RC p (algebraMap O C w) (fun τ a => χ τ a) φ) :
    (D.bc (R'.restrictScalars O)).TestFacts R' p (algebraMap O' Ω' (algebraMap O O' w))
      (fun τ a => algebraMap O' Ω' (χ₀ τ a)) φ := by sorry
