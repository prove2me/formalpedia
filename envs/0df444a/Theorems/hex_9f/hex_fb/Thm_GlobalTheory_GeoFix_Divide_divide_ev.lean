-- Prove2me | Theorems.hex_9f.hex_fb.Thm_GlobalTheory_GeoFix_Divide_divide_ev
-- name    : GlobalTheory.GeoFix.Divide.divide_ev
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T17:17:28.96822+00:00
-- url     : https://prove2.me/theorems/9ffb5b68-ef2d-5f35-a39b-dfae7cb80b66
-- title:
--   Divide: divide ev
-- statement:
--   The Divide construction uses the divide ev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IntegralOfExpansionSumEqPrimePowMulIsEval.lean#L15-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IntegralOfExpansionSumEqPrimePowMulIsEval.lean#L15-L86

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_c2.hex_16.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AlgebraMapZpInjective
import Definitions.hex_95.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvalSeriesAndDerivUniqueOfCoefficients
import Definitions.hex_cf.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvalSeriesCongIffCoeffAndIsUnitStatement
import Definitions.hex_6d.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFinitePadicSpanOfPowPMulMemStatement
import Definitions.hex_fa.hex_28.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralOfExpansionSumEqPrimePowMulIsEval
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois GlobalTheory.GeoFix
noncomputable section
open GlobalTheory GlobalTheory.GeoFix GlobalTheory.GeoFix.Divide

theorem GlobalTheory.GeoFix.Divide.divide_ev : ∀ (p : ℕ) [Fact p.Prime] (Ω : Type) [Field Ω] [Algebra (O0 p) Ω], IsClo p Ω →
    ∀ (T : Tower p Ω) (n : ℕ) (ψ : O0 p →+* Ω), IsReb T n ψ → ∀ (d : ℕ) (e : Fin d → Ω) (a : Fin d → Lau p),
    (∀ t, IsInt p (e t) ∧ IsAlgZp p (e t)) → ∀ (v : ℕ) (o : Ω), IsInt p o →
    ∑ t, e t * ψ (algebraMap (Lau p) (O0 p) (a t)) = (p : Ω) ^ v * o → ∃ (c : ℤ → Ω) (x' : Ω), Ev ψ c o x' := by sorry
