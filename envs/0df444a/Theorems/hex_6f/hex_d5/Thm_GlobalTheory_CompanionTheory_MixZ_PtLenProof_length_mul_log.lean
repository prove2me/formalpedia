-- Prove2me | Theorems.hex_6f.hex_d5.Thm_GlobalTheory_CompanionTheory_MixZ_PtLenProof_length_mul_log
-- name    : GlobalTheory.CompanionTheory.MixZ.PtLenProof.length_mul_log
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T15:23:49.942547+00:00
-- url     : https://prove2.me/theorems/6fd573c1-7fa2-5205-8de1-f50232dab485
-- title:
--   Pt Len Proof: length mul log
-- statement:
--   The Pt Len Proof construction uses the length mul log property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MixedPointLengthFormula.lean#L264-L283
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MixedPointLengthFormula.lean#L264-L283

import Mathlib
import Definitions.hex_fa.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSmoothHermCombLine
import Definitions.hex_f6.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ResidueFieldMapPtCoordSndM
import Definitions.hex_62.hex_27.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MultiprojectivePrimeEqPointIdeal
import Definitions.hex_fd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FiniteResidueFieldOfIsClosedOfLocallyOfFiniteTyp
import Definitions.hex_19.hex_5e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockImageInverse
import Definitions.hex_20.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PointIdealMultiprojectivePrime
import Definitions.hex_6d.hex_10.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MixedPointLengthFormula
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
open CategoryTheory AlgebraicGeometry Limits TopologicalSpace MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.ProjSpace GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.ArInt
open GroundTheory.Arith.SchemeCoh GroundTheory.Arith.SchemeCoh.ProjSpace
open ReciprocityTheory.ChartRestriction.G.Geo (MRing IsMultiHomog geoNum charOf mCoordIdeal mConeMap)
open GlobalTheory.CompanionTheory.MPDict
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MixZ GlobalTheory.CompanionTheory.MixZ.PtLenProof
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem GlobalTheory.CompanionTheory.MixZ.PtLenProof.length_mul_log [Finite Ω] (y : (Σ k, ι k) → Ω) (c c₀ : ∀ k, ι k) (hc : ∀ k, y ⟨k, c k⟩ ≠ 0)
    (h₁ : ∀ k, y ⟨k, c₀ k⟩ = 1) (hy : Subfield.closure (Set.range y) = ⊤) (p : ℕ) [hp : Fact p.Prime] [CharP Ω p] :
    (((Module.length ℤ (MRing ι ⧸ (mCoordIdeal y ⊔ chartI c))).toNat : ℤ) : ℝ) * Real.log p =
      Real.log (Nat.card Ω) := by sorry
