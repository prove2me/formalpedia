-- Prove2me | Theorems.hex_7a.hex_d1.Thm_UpperTheory_kvalGe_theta_of_shape
-- name    : UpperTheory.kvalGe_theta_of_shape
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T06:20:28.899139+00:00
-- url     : https://prove2.me/theorems/7ad1d755-3818-5678-ab9c-08bd7e0691e6
-- title:
--   Upper Theory: kval Ge theta of shape
-- statement:
--   The Upper Theory construction uses the kval Ge theta of shape property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/OrbitLabellings/KvalGeThetaOfShape.lean#L155-L204
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/OrbitLabellings/KvalGeThetaOfShape.lean#L155-L204

import Mathlib
import Definitions.hex_f2.hex_96.Def_Development_AutomorphicArithmetic_OrbitLabellings_ColDefs
import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Definitions.hex_51.hex_17.Def_Development_AutomorphicArithmetic_OrbitLabellings_ExistsNonnegDualFnumSubLeOfDemandNearMul
import Definitions.hex_19.hex_46.Def_Development_AutomorphicArithmetic_OrbitLabellings_KvalGeOfNormMfactMulCoeffLe
import Definitions.hex_46.hex_df.Def_Development_AutomorphicArithmetic_OrbitLabellings_NormMfactMulCoeffLeOfB0S
import Definitions.hex_0b.hex_81.Def_Development_AutomorphicArithmetic_OrbitLabellings_KvalGeThetaOfShape
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G UpperTheory.G2 Classical
open UpperTheory.OrbitRadiiBounds

theorem UpperTheory.kvalGe_theta_of_shape :
    ∀ (D : D7) (L : SizeData₂ D) (X : Inst D L) (E : OrbitPlaces.Ent D), OrbitPlaces.Shape D L X E →
    ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → IsResidueClassZero D p → hP D p ≠ 0 → ∀ [NeZero (nP D p)], (p : ℝ) ≤ L.sc.X'' D.R.n → ∀ u, ∀ i < D.R.m,
    ∀ Th : MvPowerSeries (OrbitPlaces.Pl D × Fin (D.R.N i) × Fin (D.R.N (i + 1))) ℂ_[p], HasThetaProductForm p (nP D p) (posPl D p) Th →
    product_zeroth_first_parts.KvalGe (D.R.N i) (D.R.N (i + 1)) p (E.nu u i) Th
      ((∑ z ∈ kindBC D p, FOrb D (i + 1) p z) / (nP D p : ℝ) -
        ((D.R.k : ℝ) - 1) * (∑ z ∈ kindBC D p, wPl D (i + 1) z) / (p : ℝ) ^ 3 - 8 * (∑ z ∈ kindBC D p, wPl D (i + 1) z) / p -
        3 * (D.R.f : ℝ) * Nm D ^ 2 * Real.logb p L.sc.a) := by sorry
