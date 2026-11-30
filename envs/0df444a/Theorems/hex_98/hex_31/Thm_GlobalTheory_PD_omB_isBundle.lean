-- Prove2me | Theorems.hex_98.hex_31.Thm_GlobalTheory_PD_omB_isBundle
-- name    : GlobalTheory.PD.omB_isBundle
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T22:38:19.407681+00:00
-- url     : https://prove2.me/theorems/9831cb0c-f162-5d8b-86f9-642ba083d390
-- title:
--   PD: om B is Bundle
-- statement:
--   The PD construction uses the om B is Bundle property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RegularFormsIsBundleProjectiveCover.lean#L20-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RegularFormsIsBundleProjectiveCover.lean#L20-L68

import Mathlib
import Definitions.hex_81.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DlogRatioVolumeFormNeZero
import Definitions.hex_4b.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteCoverChartSmoothNormal
import Definitions.hex_f6.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralClosureProjectiveOverStandardOpenRingStatement
import Definitions.hex_bc.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KahlerFormsOverSubalgebraClosurePropertiesStatement
import Definitions.hex_2a.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanRegularFormsFiniteProjectiveSmoothStatement
import Definitions.hex_8d.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KahlerFormsOverSubalgebraComapSpanEqTopStatement
import Definitions.hex_07.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanEqTopOfStableOfIsFractionRingStatement
import Definitions.hex_7d.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteProjectiveSpanOfIntegralClosureStatement
import Definitions.hex_81.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PulledBackFormsIntersectionEqChartLocalizationStatement
import Definitions.hex_60.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularFormsIsBundleProjectiveCover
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
open GlobalTheory.PD GlobalTheory.CechDR KaehlerDifferential
open GlobalTheory GlobalTheory.PD

theorem GlobalTheory.PD.omB_isBundle : ∀ (k : Type) [Field k] [CharZero k] (F K : Type) [Field F] [Field K] [Algebra k F] [Algebra k K] [Algebra F K] [IsScalarTower k F K] (d : ℕ) (x : Fin (d + 1) → F), IsFinCover k K x → ∀ (p : ℕ) (W : Type) [AddCommGroup W] [Module K W] [Module F W] [Module k W] [IsScalarTower F K W] [IsScalarTower k F W] [IsScalarTower k K W] (e : W →ₗ[K] DR k K), Function.Injective e → LinearMap.range e = ⋀[K]^p Ω[K⁄k] → IsBundle k x fun I => (omB k K (rB k K x I) p).comap (e.restrictScalars k) := by sorry
