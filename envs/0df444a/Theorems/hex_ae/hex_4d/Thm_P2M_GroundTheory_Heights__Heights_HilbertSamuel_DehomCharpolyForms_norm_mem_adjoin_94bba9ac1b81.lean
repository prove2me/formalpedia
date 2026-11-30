-- Prove2me | Theorems.hex_ae.hex_4d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_DehomCharpolyForms_norm_mem_adjoin_94bba9ac1b81
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_DehomCharpolyForms_norm_mem_adjoin_94bba9ac1b81
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:32:21.017228+00:00
-- url     : https://prove2.me/theorems/ae4d3ade-df74-5c66-9f2a-e30a195e60bf
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Dehom Charpoly Forms norm mem adjoin 94bba9ac1b81: P2 M Ground Theory Heights  Heights Hilbert Samuel Dehom Charpoly Forms norm mem adjoin 94bba9ac1b
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Dehom Charpoly Forms norm mem adjoin 94bba9ac1b81 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Dehom Charpoly Forms norm mem adjoin 94bba9ac1b81 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PDehomCharpolyForms.lean#L227-L234
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PDehomCharpolyForms.lean#L227-L234

import Mathlib
import Definitions.hex_0e.hex_19.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsDehomCharpolyForms
import Definitions.hex_aa.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPullFormsGeneric
import Definitions.hex_ba.hex_4e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PDehomCharpolyForms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.DehomCharpolyForms
open scoped IntermediateField.algebraAdjoinAdjoin

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_DehomCharpolyForms_norm_mem_adjoin_94bba9ac1b81 {Ω : Type} [Field Ω] [CharZero Ω] (S : Set Ω) [IsIntegrallyClosed (Algebra.adjoin ℚ S)]
    {y : Ω} (hy : IsIntegral (Algebra.adjoin ℚ S) y) :
    ((Algebra.norm (IntermediateField.adjoin ℚ S) y : IntermediateField.adjoin ℚ S) : Ω) ∈
      Algebra.adjoin ℚ S := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«DehomCharpolyForms».«norm_mem_adjoin» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_DehomCharpolyForms_norm_mem_adjoin_94bba9ac1b81
