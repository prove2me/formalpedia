-- Prove2me | Theorems.hex_5b.hex_05.Thm_GlobalTheory_mvPowerSeries_algHom_ext_of_isNilpotent
-- name    : GlobalTheory.mvPowerSeries_algHom_ext_of_isNilpotent
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-17T23:17:59.040194+00:00
-- url     : https://prove2.me/theorems/5b0539ae-286e-5cef-b35d-46591d665727
-- title:
--   Global Theory: mv Power Series alg Hom ext of is Nilpotent
-- statement:
--   The Global Theory construction uses the mv Power Series alg Hom ext of is Nilpotent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MvPowerSeriesAlgHomExtOfIsNilpotentX.lean#L10-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MvPowerSeriesAlgHomExtOfIsNilpotentX.lean#L10-L45

import Mathlib
import Definitions.hex_d9.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WittOnFalse
import Definitions.hex_a7.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalCoboundarySmul
import Definitions.hex_d9.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobKerIdealLeAugIdeal
import Definitions.hex_e9.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MvPowerSeriesAlgHomKillHighOrder
import Definitions.hex_ca.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MvPowerSeriesAlgHomExtOfIsNilpotentX
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Katz
open GlobalTheory

theorem GlobalTheory.mvPowerSeries_algHom_ext_of_isNilpotent :
    ∀ (k : Type) [CommRing k] (σ : Type) [Finite σ] (A : Type) [CommRing A] [Algebra k A],
      ∀ φ ψ : MvPowerSeries σ k →ₐ[k] A, (∀ i, IsNilpotent (φ (X i))) →
        (∀ i, φ (X i) = ψ (X i)) → φ = ψ := by sorry
