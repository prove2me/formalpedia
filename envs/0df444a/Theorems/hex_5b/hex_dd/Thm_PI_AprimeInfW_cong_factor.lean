-- Prove2me | Theorems.hex_5b.hex_dd.Thm_PI_AprimeInfW_cong_factor
-- name    : PI.AprimeInfW.cong_factor
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:39:32.771119+00:00
-- url     : https://prove2.me/theorems/5bdd026a-f404-5d36-8053-0e892c496552
-- title:
--   Aprime Inf W: cong factor
-- statement:
--   The Aprime Inf W construction uses the cong factor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ArchimedeanOrbitMeasures/PjCong.lean#L58-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ArchimedeanOrbitMeasures/PjCong.lean#L58-L144

import Mathlib
import Definitions.hex_f4.hex_d3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_MpOfIsomProd
import Definitions.hex_66.hex_36.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_PjCong
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.AprimeInfW
open MeasureTheory Matrix

theorem PI.AprimeInfW.cong_factor {m : ℕ} {η : Type} [Fintype η] (H : EuclideanSpace ℝ η →ₗ[ℝ] Matrix (Fin m) (Fin m) ℂ)
    (hH : ∀ t, (H t)ᴴ = H t) (hn : ∀ t, ∑ i, ∑ j, ‖H t i j‖ ^ 2 = ‖t‖ ^ 2)
    (hs : ∀ M : Matrix (Fin m) (Fin m) ℂ, Mᴴ = M → ∃ t, H t = M) (B : Matrix (Fin m) (Fin m) ℂ)
    (hB : B.det ≠ 0) :
    (volume : Measure (EuclideanSpace ℝ η)).map (congH H hH hn hs B) =
      ENNReal.ofReal (Complex.normSq B.det ^ m)⁻¹ • volume := by sorry
