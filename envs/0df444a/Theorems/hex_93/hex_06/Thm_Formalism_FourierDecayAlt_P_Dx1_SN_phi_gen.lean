-- Prove2me | Theorems.hex_93.hex_06.Thm_Formalism_FourierDecayAlt_P_Dx1_SN_phi_gen
-- name    : Formalism.FourierDecayAlt.P.Dx1.SN.phi_gen
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T16:44:55.952583+00:00
-- url     : https://prove2.me/theorems/9306aaf4-24aa-54ef-8837-6555ffcbb62a
-- title:
--   SN: phi gen
-- statement:
--   The SN construction uses the phi gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ComponentFamilySettingOfSetting.lean#L64-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ComponentFamilySettingOfSetting.lean#L64-L85

import Definitions.hex_ac.hex_9f.Def_Formalism_HermitianCurvature_StatementD
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.D Formalism.REAL Formalism.QuantumDeterminants MeasureTheory
open scoped ComplexConjugate Matrix
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Dx1 Formalism.FourierDecayAlt.P.Dx1.SN
noncomputable section

theorem Formalism.FourierDecayAlt.P.Dx1.SN.phi_gen {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] (k : ℕ) {p : ℕ} (hp : p = 0) (ρ : ℕ)
    (σ : Equiv.Perm (Fin p)) (d : Fin p → ℂ) (z z' : Fin (2 * (p + 0 + ρ) + k + 1) → ℂ)
    (hz : inWb k (p + 0 + ρ) z) (hz' : inWb k (p + 0 + ρ) z') (F₁ : B.Mat k (p + 0 + ρ) → E)
    (Z : G.Mat 0) (γ : B.Mat k ρ) :
    U.PhiFun k (p := p) (s := 0) ρ σ d z z' F₁ Z γ = F₁ (castM (by omega) γ) := by sorry
