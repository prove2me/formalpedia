-- Prove2me | Theorems.hex_d3.hex_10.Thm_P2M_PositivityTheory_KB_WhittakerCocycle_fderiv_psi__b3aa6f7e4744
-- name    : P2M_PositivityTheory_KB_WhittakerCocycle_fderiv_psi__b3aa6f7e4744
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T16:27:33.157705+00:00
-- url     : https://prove2.me/theorems/d310ba24-f8b1-5e64-ab44-96c433ecb287
-- title:
--   P2 M Positivity Theory KB Whittaker Cocycle fderiv psi  b3aa6f7e4744: P2 M Positivity Theory KB Whittaker Cocycle fderiv psi  b3aa6f7e4744
-- statement:
--   The P2 M Positivity Theory KB Whittaker Cocycle fderiv psi  b3aa6f7e4744 construction uses the P2 M Positivity Theory KB Whittaker Cocycle fderiv psi  b3aa6f7e4744 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/WhittakerSmoothForms/ActHomApply.lean#L72-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/WhittakerSmoothForms/ActHomApply.lean#L72-L75

import Definitions.hex_09.hex_c9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_SBridgeAlt
import Definitions.hex_c7.hex_62.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_WhittakerSmoothForms_BfDep
import Definitions.hex_19.hex_5b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_WhittakerSmoothForms_EvEqLc
import Definitions.hex_f5.hex_5b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_WhittakerSmoothForms_ExtDerivDelG
import Definitions.hex_a8.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_WhittakerSmoothForms_ExtDerivCongrNhds
import Definitions.hex_40.hex_a2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_WhittakerSmoothForms_AltSmulRightComp
import Definitions.hex_b7.hex_62.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_WhittakerSmoothForms_PosDefOfSphere
import Definitions.hex_cc.hex_86.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_WhittakerSmoothForms_ActHomApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL
open PositivityTheory PositivityTheory.KB
open PositivityTheory.KB.WhittakerCocycle
variable {L : Type} [Field L] [NumberField L] {N : ℕ}

theorem P2M_PositivityTheory_KB_WhittakerCocycle_fderiv_psi__b3aa6f7e4744 {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {Γ : Type} [Group Γ]
    {U : Set V} {A : Γ →* (V →L[ℝ] V)} {φ : V → ℝ} (H : Hyp U A φ) (γ : Γ) {p : V} (hp : A γ⁻¹ p ∈ U) :
    fderiv ℝ (psi A φ γ) p = (fderiv ℝ φ (A γ⁻¹ p)).comp (A γ⁻¹) := by sorry

alias «PositivityTheory».«KB».«WhittakerCocycle».«fderiv_psi'» := P2M_PositivityTheory_KB_WhittakerCocycle_fderiv_psi__b3aa6f7e4744
