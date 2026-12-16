-- Prove2me | Theorems.hex_91.hex_9f.Thm_GlobalTheory_Mum_ThetaLevels_conj_eq_of_pow_eq_one
-- name    : GlobalTheory.Mum.ThetaLevels.conj_eq_of_pow_eq_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T07:37:27.480306+00:00
-- url     : https://prove2.me/theorems/919fa248-a782-539f-9d1a-4a24982e0c20
-- title:
--   Theta Levels: conj eq of pow eq one
-- statement:
--   The Theta Levels construction uses the conj eq of pow eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaLevelLabelsGaloisConjEqSerreLemma.lean#L37-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaLevelLabelsGaloisConjEqSerreLemma.lean#L37-L63

import Mathlib
import Definitions.hex_0f.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProjOverWeierstrass
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_d3.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniTrait
import Definitions.hex_34.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelPointsAlgClosureFractionRingBijective
import Definitions.hex_a9.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLevelStructureRationalThetaPointSubfield
import Definitions.hex_7c.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsTateIsoOfLevel
import Definitions.hex_a7.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LabTors
import Definitions.hex_e4.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionLabelsOneTraitWeilPairingBijectionStatement
import Definitions.hex_10.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionLabelsTraitCompatibleLevelsMulStatement
import Definitions.hex_97.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLevelPointMulLevelStatement
import Definitions.hex_69.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTorsionLabelingGaloisConjugateAlgClosureStatement
import Definitions.hex_20.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaPointConjAlgClosureAutomorphismStatement
import Definitions.hex_48.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionLabelingsEqOfThetaPointPairingsOrderNStatement
import Definitions.hex_2a.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLevelLabelsGaloisConjEqSerreLemma
import Theorems.hex_7a.hex_d3.Thm_GlobalTheory_TUniq_MapBy_lab
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
noncomputable section
open GlobalTheory GlobalTheory.Mum GlobalTheory.Mum.ThetaLevels
variable {R : Type} [CommRing R] [IsDomain R]

theorem GlobalTheory.Mum.ThetaLevels.conj_eq_of_pow_eq_one [IsLocalRing R] (hR : Base R) (D : DegData R (maximalIdeal R))
    (A : PolAV (Sp (FractionRing R))) (lab : Labels D.toPre A) (hT : OneTrait D.toPre A lab) {n : ℕ} (hn : 1 ≤ n)
    (hnK : (n : Kb R) ≠ 0) (σ : Kb R →ₐ[FractionRing R] Kb R)
    (hQ : ∀ p p' : QkPt D.toPre (Kb R) n, QkExt σ.toRingHom p p' → QkPt.Equiv D.toPre (Kb R) p p')
    (hA : ∀ y : TFK (R := R) (Kb R) ⟶ A.A, y ^ n = 1 → spMap σ.toRingHom ≫ y.left = y.left)
    {M d : ℕ} (hd : 1 ≤ d) (hM : M = n * d) (x₂ : QkPt D.toPre (Kb R) M → (TFK (R := R) (Kb R) ⟶ A.A))
    (hx₂ : ∀ p p', QkExt σ.toRingHom p p' → (x₂ p').left = spMap σ.toRingHom ≫ (lab M p).left)
    (h₂ : LabTors D.toPre A M x₂) (p' : QkPt D.toPre (Kb R) M) (hp' : lab M p' ^ n = 1) : x₂ p' = lab M p' := by sorry
