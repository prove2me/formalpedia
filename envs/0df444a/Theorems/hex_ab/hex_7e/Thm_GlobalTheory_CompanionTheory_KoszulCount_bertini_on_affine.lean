-- Prove2me | Theorems.hex_ab.hex_7e.Thm_GlobalTheory_CompanionTheory_KoszulCount_bertini_on_affine
-- name    : GlobalTheory.CompanionTheory.KoszulCount.bertini_on_affine
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-05T19:45:58.040674+00:00
-- url     : https://prove2.me/theorems/ab7ede8c-0b80-5d54-852b-c9755b24a674
-- title:
--   Koszul Count: bertini on affine
-- statement:
--   The Koszul Count construction uses the bertini on affine property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GenericSectionsCotangentIndep.lean#L90-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GenericSectionsCotangentIndep.lean#L90-L143

import Mathlib
import Definitions.hex_12.hex_9a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ChernDegreeComplex_0a34cd117852e841
import Definitions.hex_f1.hex_8c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsPresents_abafc9138d90d841
import Definitions.hex_aa.hex_50.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsFiniteSubsetNonzeroLocus
import Definitions.hex_8e.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericResidueLinearIndependence
import Definitions.hex_1c.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_InterNumEqSumLengthMulInterNumRed
import Definitions.hex_30.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GoodStalks
import Definitions.hex_14.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GenericSectionsCotangentIndep
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.Published.ArDegreeModel GlobalTheory.QCoh
open IsLocalRing
open GlobalTheory.CompanionTheory.KoszulCount
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KoszulCount

theorem GlobalTheory.CompanionTheory.KoszulCount.bertini_on_affine (Y : Var ℂ) (L : LB Y.X) (n d : ℕ) (b : Fin n → L.Sec) (c : L.ι)
    {V : Y.X.Opens} (hV : IsAffineOpen V) (hVc : V ≤ L.U c) :
    ∃ Q : MvPolynomial (Fin d × Fin n) ℂ, Q ≠ 0 ∧
      ∀ u : Fin d × Fin n → ℂ, MvPolynomial.eval u Q ≠ 0 →
      ∀ (x : Y.X) (hx : x ∈ V), (∃ p, x ∈ nonzeroLocus (b p)) →
        LinearIndependent (ResidueField (Y.X.presheaf.stalk x))
          (fun j : {j : Fin d // Y.X.presheaf.germ (L.U c) x (hVc hx)
              ((∑ p, algebraMap ℂ Γ(Y.X, ⊤) (u (j, p)) • b p).f c) ∈
                maximalIdeal (Y.X.presheaf.stalk x)} =>
            ((maximalIdeal (Y.X.presheaf.stalk x)).toCotangent ⟨_, j.2⟩ :
              CotangentSpace (Y.X.presheaf.stalk x))) := by sorry
