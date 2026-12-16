-- Prove2me | Theorems.hex_92.hex_f0.Thm_GlobalTheory_LatSumCmp_defTerm_pair
-- name    : GlobalTheory.LatSumCmp.defTerm_pair
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-14T05:34:53.869662+00:00
-- url     : https://prove2.me/theorems/92f0a387-2b5c-5166-8844-5ad6219e5f7e
-- title:
--   Lat Sum Cmp: def Term pair
-- statement:
--   The Lat Sum Cmp construction uses the def Term pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolydiscCmUniformization.lean#L205-L220
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolydiscCmUniformization.lean#L205-L220

import Mathlib
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_0f.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolydiscCmUniformization
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_a8.hex_14.Thm_GlobalTheory_IndefiniteRowSideFullHecke_OmegaFactorization_eisClass_mk
import Theorems.hex_64.hex_1a.Thm_GlobalTheory_IndefiniteRowSideFullHecke_OmegaFactorization_latM_eq_dual
import Theorems.hex_d1.hex_2c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_OmegaFactorization_latPt_ne_zero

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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField
  IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.RealMult GlobalTheory.CMVal GlobalTheory.LatVal GlobalTheory.LatJet
open GlobalTheory.IndefiniteRowSideFullHecke.ClassZetaValuationBounds (IsClassZetaVals)
open GlobalTheory.IndefiniteRowSideFullHecke.DefiningCoordinates (IsDefSum polydisc defCoord cWt)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.LatSumCmp
open GlobalTheory.IndefiniteRowSideFullHecke.OmegaFactorization (LatPair latRel eisClass eisTerm latPt latM_eq_dual eisClass_mk latPt_ne_zero)
variable {E : Type} [Field E] [NumberField E] {I : Type} [Fintype I]

theorem GlobalTheory.LatSumCmp.defTerm_pair (φ : I → E →+* ℂ) (z : I → ℂ) (ue : Fin (Module.finrank ℚ (FR E)) ≃ I)
    (e : Fin (Module.finrank ℚ (FR E)) ≃ (FR E →+* ℝ)) (τ : (FR E →+* ℝ) → ℂ)
    (lam : Fin (Module.finrank ℚ (FR E)) → ℂ) (x : E) (p : FR E × FR E)
    (hW : wPt φ z ue x = vPt e τ lam p) (k : ℕ) (σ : ℂ) :
    GlobalTheory.IndefiniteRowSideFullHecke.DefiningCoordinates.defTerm φ k z σ x =
      ((∏ j, lam j)⁻¹ ^ k * ((‖∏ j, lam j‖ : ℝ) : ℂ) ^ (-2 * σ)) * eisTerm k σ τ p := by sorry
