-- Prove2me | Theorems.hex_68.hex_57.Thm_GlobalTheory_HCF_finiteDimensional_cuspGL
-- name    : GlobalTheory.HCF.finiteDimensional_cuspGL
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T06:38:11.289717+00:00
-- url     : https://prove2.me/theorems/68575864-e3d1-5c8a-89c1-c7ea7af7b2a1
-- title:
--   HCF: finite Dimensional cusp GL
-- statement:
--   The HCF construction uses the finite Dimensional cusp GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteDimensionalCuspidalFormsGLTotallyComplex.lean#L16-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteDimensionalCuspidalFormsGLTotallyComplex.lean#L16-L71

import Mathlib
import Definitions.hex_2a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemBand
import Definitions.hex_30.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalOfTotallyBoundedSupNormBallStatement
import Definitions.hex_e4.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormLeSupWiderBandGenCentralEigenformsStatement
import Definitions.hex_8f.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalHarishChandraFiniteFormBoundedDetNormBanStatement
import Definitions.hex_58.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraFormsEquicontinuousOnBandStatement
import Definitions.hex_7b.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspFormsUniformlySmallOutsideCompactBandStatement
import Definitions.hex_8b.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotallyBoundedSupOfEquicontinuousInvariantTailsStatement
import Definitions.hex_6c.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalCuspidalFormsGLTotallyComplex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory GlobalTheory.CuspRep GlobalTheory.HCF Topology
open GlobalTheory GlobalTheory.HCF

theorem GlobalTheory.HCF.finiteDimensional_cuspGL : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ), ∀ (L : Subgroup (GL (Fin a) (Af E))), IsOpen (L : Set (GL (Fin a) (Af E))) → ∀ W : Submodule ℂ (Kinf E a → ℂ), FiniteDimensional ℂ W → ∀ X : Set (Module.End ℂ (Sm E a) → ℂ), X.Finite → ∀ N : ℕ, ∀ V : Submodule ℂ (Sm E a), V ≤ Submodule.span ℂ (GlobalTheory.HCF.formsGL E a L W X N) → (∀ φ ∈ V, IsCuspidal φ.1) → FiniteDimensional ℂ V := by sorry
