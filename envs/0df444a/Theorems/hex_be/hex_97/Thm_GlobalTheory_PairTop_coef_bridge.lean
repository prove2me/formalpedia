-- Prove2me | Theorems.hex_be.hex_97.Thm_GlobalTheory_PairTop_coef_bridge
-- name    : GlobalTheory.PairTop.coef_bridge
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T08:54:55.722087+00:00
-- url     : https://prove2.me/theorems/be97dc74-713d-5188-bd93-d5646fed3817
-- title:
--   Pair Top: coef bridge
-- statement:
--   The Pair Top construction uses the coef bridge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SiegelUnitEdgeClassKummerDlogCongruence.lean#L174-L287
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SiegelUnitEdgeClassKummerDlogCongruence.lean#L174-L287

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_13.hex_28.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EdgeCupProps
import Definitions.hex_1b.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsAlgZpMapOfAlgebraic
import Definitions.hex_b9.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsLogDerivQExpansionModPrimePowUnique
import Definitions.hex_ec.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLogDerivQExpansionModPrimePowOfTranslation
import Definitions.hex_80.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvalSeriesCongIffCoeffAndIsUnit
import Definitions.hex_7b.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvOfFintype
import Definitions.hex_40.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_Geofix
import Definitions.hex_3d.hex_be.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsLocalValueOfQuotientAddOfCommonDenominator
import Definitions.hex_dd.hex_54.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IoConstOfMem
import Definitions.hex_b1.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GnFixZeta
import Definitions.hex_28.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsReparametrizationByTowerParameter
import Definitions.hex_58.hex_73.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelLogCoordsStatement
import Definitions.hex_ba.hex_81.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPrimitiveExpansionQuotientLevelOne
import Definitions.hex_44.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrimitiveHahnSeriesNotZeroDivisorModPrimePow
import Definitions.hex_30.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrimitiveHahnSeriesInvertibleModPrimePow
import Definitions.hex_50.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MulOfIsPrimitiveIntegralHahnGauss
import Definitions.hex_e4.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemTranslationInvariantSubfieldIffExponents
import Definitions.hex_a5.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitEdgeClassKummerDlogCongruence
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_33.hex_3e.Thm_Formalism_G_LogP_hb0

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois
noncomputable section
open GlobalTheory GlobalTheory.PairTop
variable {p : ℕ} [hp : Fact p.Prime] {Ωl : Type} [Field Ωl] [Algebra (O0 p) Ωl]

theorem GlobalTheory.PairTop.coef_bridge {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (A : ValuationSubring Ω)
    (hpA : ((p : ℕ) : Ω) ∈ A.nonunits) (hclo : IsClo p Ωl) (T : GlobalTheory.K5.Tower p Ωl) (j : Ω →+* Ωl)
    (hint : ∀ x, x ∈ A ↔ IsInt p (j x)) (L n K0 : ℕ) (ψ : O0 p →+* Ωl) (hψ : IsReb T L ψ)
    (PA PB φ : HahnSeries ℚ Ω) (hPA : Prim A PA) (hPB : Prim A PB)
    (sA : GlobalTheory.DlEx.Sp (p ^ L) PA) (sB : GlobalTheory.DlEx.Sp (p ^ L) PB) (sφ : GlobalTheory.DlEx.Sp (p ^ L) φ) (hφA : ∀ r, φ.coeff r ∈ A)
    (hφ : ∀ r, CgA A p n ((φ * PA * PB).coeff r)
      ((theta ((p ^ L : ℕ) : ℚ) PA * PB - PA * theta ((p ^ L : ℕ) : ℚ) PB).coeff r))
    (a a' b b' : Ωl) (hEa : Ev ψ (fun m : ℤ => j (PA.coeff ((m : ℚ) / (p : ℚ) ^ L))) a a')
    (hEb : Ev ψ (fun m : ℤ => j (PB.coeff ((m : ℚ) / (p : ℚ) ^ L))) b b') (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (D : ℚ → Ω) (m0 : ℤ) (hDA : ∀ r, D r ∈ A) (hDs : ∀ r, D r ≠ 0 → ∃ m : ℤ, m0 ≤ m ∧ r = (m : ℚ) / (p : ℚ) ^ L)
    (DL : HahnSeries ℤ Ωl) (dv dv' : Ωl) (hED : Ev ψ DL.coeff dv dv')
    (hDc : ∀ m : ℤ, Cong p n (DL.coeff m) (j (D ((m : ℚ) / (p : ℚ) ^ L))))
    (hv : Cong p n ((p : Ωl) ^ K0 * (a' / a - b' / b)) dv) (r : ℚ) :
    CgA A p n ((p : Ω) ^ K0 * φ.coeff r) (D r) := by sorry
