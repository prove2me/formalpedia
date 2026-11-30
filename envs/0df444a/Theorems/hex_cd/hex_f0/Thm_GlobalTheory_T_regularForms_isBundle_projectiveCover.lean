-- Prove2me | Theorems.hex_cd.hex_f0.Thm_GlobalTheory_T_regularForms_isBundle_projectiveCover
-- name    : GlobalTheory.T.regularForms_isBundle_projectiveCover
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T22:39:41.403452+00:00
-- url     : https://prove2.me/theorems/cdf0972f-9269-5428-958c-7d8fd0c8f5d1
-- title:
--   T: regular Forms is Bundle projective Cover
-- statement:
--   The T construction uses the regular Forms is Bundle projective Cover property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RegularFormsIsBundleProjectiveCoverStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RegularFormsIsBundleProjectiveCoverStatement.lean#L7-L8

import Mathlib
import Definitions.hex_60.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularFormsIsBundleProjectiveCover
import Mathlib
import Definitions.hex_81.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DlogRatioVolumeFormNeZero
import Definitions.hex_3c.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularFormsIsBundleProjectiveCoverStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PD GlobalTheory.CechDR KaehlerDifferential
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.regularForms_isBundle_projectiveCover : ∀ (k : Type) [Field k] [CharZero k] (F K : Type) [Field F] [Field K] [Algebra k F] [Algebra k K] [Algebra F K] [IsScalarTower k F K] (d : ℕ) (x : Fin (d + 1) → F), IsFinCover k K x → ∀ (p : ℕ) (W : Type) [AddCommGroup W] [Module K W] [Module F W] [Module k W] [IsScalarTower F K W] [IsScalarTower k F W] [IsScalarTower k K W] (e : W →ₗ[K] DR k K), Function.Injective e → LinearMap.range e = ⋀[K]^p Ω[K⁄k] → IsBundle k x fun I => (omB k K (rB k K x I) p).comap (e.restrictScalars k) := by sorry
