-- Prove2me | Theorems.hex_72.hex_b3.Thm_GlobalTheory_PeriodFormCompare_main
-- name    : GlobalTheory.PeriodFormCompare.main
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T09:55:40.056811+00:00
-- url     : https://prove2.me/theorems/72b3aea7-e6da-5026-85d3-ee2fcabe9126
-- title:
--   Period Form Compare: main
-- statement:
--   The Period Form Compare construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/ExistsPsiCoordOfIsPsiCoord.lean#L259-L306
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/ExistsPsiCoordOfIsPsiCoord.lean#L259-L306

import Mathlib
import Definitions.hex_47.hex_8b.Def_Formalism_LocalToGlobal_ProjectiveLattices_BetaAtSymm
import Definitions.hex_fc.hex_a2.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_GeneratorValues
import Definitions.hex_01.hex_20.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_BetaAtClosedPoint
import Definitions.hex_ed.hex_db.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsPsiCoordOfIsPsiCoord
import Theorems.hex_d0.hex_03.Thm_GlobalTheory_PsiCoordLocal_main
import Theorems.hex_f7.hex_2e.Thm_GlobalTheory_PsiZero_main
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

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
open CategoryTheory AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out IsLocalRing Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.GeneratorValues
open GlobalTheory GlobalTheory.PeriodFormCompare
variable {R : Type} [CommRing R] [IsDomain R]

theorem GlobalTheory.PeriodFormCompare.main :
    (∀ (R : Type) [CommRing R] [IsDomain R] (D : DegPre R) (χ : D.X) (r : R),
      PsiCoord D χ r ↔ ∃ x, IsPsiCoord D χ x ∧ x.val = algebraMap R (FractionRing R) r) ∧
    (∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R] (D : DegData R (maximalIdeal R)) (χ : D.toPre.X),
      ordPsi D.toPre χ = psiOrd D χ ∧ (∃ r, PsiCoord D.toPre χ r) ∧
      ∀ x, IsPsiCoord D.toPre χ x ↔ ∃ r, PsiCoord D.toPre χ r ∧ x.val = algebraMap R (FractionRing R) r) ∧
    (∀ (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R],
      (∀ (D : DegPre R) (χ : D.X), ordPsi D χ = ((psiOrd_vw D χ).toNat : ℕ∞) ∧
        (((ordPsi D χ).toNat : ℤ) = psiOrd_vw D χ ↔ D.PsiIn χ ⊤)) ∧
      (∀ (p : ℕ) (hp : IsOverPrime R p), ∃ e : ℕ, ordNat R p = e ∧ ramIdx hp = e) ∧
      ∀ (D : DegData R (maximalIdeal R)),
        (∀ χ, ∃ n : ℕ, ordPsi D.toPre χ = n ∧ psiOrd_vw D.toPre χ = n) ∧
        (∀ a b, betaZ D.toPre a b = periodForm_vw D.toPre a b) ∧
        ∀ (p : ℕ) (hp : IsOverPrime R p) (a b : D.toPre.X),
          betaP D.toPre p a b = (periodForm_vp hp D.toPre a b : ℝ)) ∧
    (∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R] (C : Type) [NormedField C],
      (∀ f : R →+* C, (∃ φ : FractionRing R →+* C, IsCentred φ ∧ φ.comp (algebraMap R (FractionRing R)) = f) ↔
        Function.Injective f ∧ (∀ r, ‖f r‖ ≤ 1) ∧ ∀ r ∈ maximalIdeal R, ‖f r‖ < 1) ∧
      ∀ (φ : FractionRing R →+* C) (hφ : IsCentred φ) (p : ℕ) (hp : IsOverPrime R p)
        (D : DegData R (maximalIdeal R)),
        (∀ χ, vPsiAt D.toPre (φ.comp (algebraMap R (FractionRing R))) p χ =
          psiOrdAt_vp hφ hp D.toPre χ * -Real.logb p ‖(p : C)‖) ∧
        (∀ a b, betaAt D.toPre (φ.comp (algebraMap R (FractionRing R))) p a b =
          periodFormAt_vp hφ hp D.toPre a b * -Real.logb p ‖(p : C)‖) ∧
        (‖(p : C)‖ = (p : ℝ)⁻¹ →
          (∀ χ, vPsiAt D.toPre (φ.comp (algebraMap R (FractionRing R))) p χ = psiOrdAt_vp hφ hp D.toPre χ) ∧
          ∀ a b, betaAt D.toPre (φ.comp (algebraMap R (FractionRing R))) p a b =
            periodFormAt_vp hφ hp D.toPre a b)) ∧
    (∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R] (C : Type) [NormedField C] (f : R →+* C) (p : ℕ),
      ((∀ r, ‖f r‖ ≤ 1) → ∃ v : LatticeVal R ℝ, ReadsAt v f p) ∧
      ∀ v : LatticeVal R ℝ, ReadsAt v f p → ∀ D : DegPre R,
        (∀ χ, (∃ r, PsiCoord D χ r ∧ f r ≠ 0) → vPsiAt D f p χ = psiVal v D χ) ∧
        ((∀ χ, ∃ r, PsiCoord D χ r ∧ f r ≠ 0) → ∀ a b, betaAt D f p a b = periodForm v D a b)) := by sorry
