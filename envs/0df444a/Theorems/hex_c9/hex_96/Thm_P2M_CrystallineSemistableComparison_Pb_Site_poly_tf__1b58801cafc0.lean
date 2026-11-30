-- Prove2me | Theorems.hex_c9.hex_96.Thm_P2M_CrystallineSemistableComparison_Pb_Site_poly_tf__1b58801cafc0
-- name    : P2M_CrystallineSemistableComparison_Pb_Site_poly_tf__1b58801cafc0
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T21:11:31.256911+00:00
-- url     : https://prove2.me/theorems/c996bc12-2e77-5624-87b8-dbd8cc991f85
-- title:
--   P2 M Crystalline Semistable Comparison Pb Site poly tf  1b58801cafc0: P2 M Crystalline Semistable Comparison Pb Site poly tf  1b58801cafc0
-- statement:
--   The P2 M Crystalline Semistable Comparison Pb Site poly tf  1b58801cafc0 construction uses the P2 M Crystalline Semistable Comparison Pb Site poly tf  1b58801cafc0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/PolynomialSiteTraces/PolyTf.lean#L90-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/PolynomialSiteTraces/PolyTf.lean#L90-L115

import Mathlib
import Definitions.hex_a1.hex_9f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_PolynomialSiteTraces_AdmissibleMap
import Definitions.hex_81.hex_df.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DividedPowerEnvelopeUniversalStatement
import Definitions.hex_72.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DividedPowerEnvelopeExpansionStatement
import Definitions.hex_4c.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TruncatedEnvelopeFiltrationQuotientStatement
import Definitions.hex_0d.hex_31.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TruncatedEnvelopeTorsionFreeStatement
import Definitions.hex_3c.hex_91.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_PolynomialSiteTraces_PolyTf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris DividedPowers GlobalTheory.PDA
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.Site
variable {O R : Type} [CommRing O] [CommRing R] {I : Ideal R} {γ : DividedPowers I} {X : Scheme.{0}}
  {q : X ⟶ Spec (CommRingCat.of O)} {κ : O →+* R ⧸ I}

theorem P2M_CrystallineSemistableComparison_Pb_Site_poly_tf__1b58801cafc0 : ∀ {O R : Type} [CommRing O] [CommRing R] {I : Ideal R} (γ : DividedPowers I) {X : Scheme.{0}}
    (q : X ⟶ Spec (CommRingCat.of O)) (κ : O →+* R ⧸ I) (l s : ℕ) (𝒱 : Set X.Opens),
    ∃ Q : Poly (sP (St (γ := γ) (p := 0) (q := q) (κ := κ) (TF l s) 𝒱)),
      ∀ r : ℤ, r ≤ s → Q.Crit (sFil _) r ∧ ∀ c : R, Q.Crit (fun r => stdI _ (some r) c) r := by sorry

alias «CrystallineSemistableComparison».«Pb».«Site».«poly_tf'» := P2M_CrystallineSemistableComparison_Pb_Site_poly_tf__1b58801cafc0
