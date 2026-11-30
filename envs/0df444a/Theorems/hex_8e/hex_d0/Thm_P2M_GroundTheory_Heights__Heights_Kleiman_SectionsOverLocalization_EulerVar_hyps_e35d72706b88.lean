-- Prove2me | Theorems.hex_8e.hex_d0.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_EulerVar_hyps_e35d72706b88
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_EulerVar_hyps_e35d72706b88
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:23:52.294409+00:00
-- url     : https://prove2.me/theorems/8ed0935e-d3dd-5f0d-9240-ee35c736f487
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Euler Var hyps e35d72706b88: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Euler Var hyps e35d72706b88
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Euler Var hyps e35d72706b88 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Euler Var hyps e35d72706b88 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/CechHcSubsingletonOfBlock.lean#L72-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/CechHcSubsingletonOfBlock.lean#L72-L94

import Mathlib
import Definitions.hex_a0.hex_bb.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsMoreFurther
import Definitions.hex_6f.hex_8b.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_IsMultiHomogIdealSpanSingleton
import Definitions.hex_0d.hex_a7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_CechHcSubsingletonOfBlock
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (cechHc quotPart Cell CechC cellMon cechZc cechBc)
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_EulerVar_hyps_e35d72706b88 :
    let v : (Σ _ : Unit, Fin 1) := ⟨(), 0⟩
    let V : Ideal (MvPolynomial (Σ _ : Unit, Fin 1) ℚ) := Ideal.span {X v}
    NumbersDVR.IsMultiHomogIdeal V ∧
      (∀ (m : Unit → ℤ) (i : ℕ), FiniteDimensional ℚ (cechHc (fun _ : Unit => Fin 1) (quotPart ℚ V) m i)) ∧
      (∀ (m : Unit → ℤ) (i : ℕ), FiniteDimensional ℚ
        (cechHc (fun _ : Unit => Fin 1) (quotPart ℚ (V.colon (Ideal.span {(X v : MvPolynomial (Σ _ : Unit, Fin 1) ℚ)}))) m i)) ∧
      (∀ (m : Unit → ℤ) (i : ℕ), FiniteDimensional ℚ
        (cechHc (fun _ : Unit => Fin 1) (quotPart ℚ (V ⊔ Ideal.span {(X v : MvPolynomial (Σ _ : Unit, Fin 1) ℚ)})) m i)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«EulerVar».«hyps» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_EulerVar_hyps_e35d72706b88
