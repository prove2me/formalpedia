-- Prove2me | Theorems.hex_cd.hex_22.Thm_GroundTheory_Global_hilbertClassFieldArtinEquiv_mk0
-- name    : GroundTheory.Global.hilbertClassFieldArtinEquiv_mk0
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:50:32.457603+00:00
-- url     : https://prove2.me/theorems/cd2231ed-e450-52ab-aed3-aa5918a2f064
-- title:
--   Global: hilbert Class Field Artin Equiv mk0
-- statement:
--   The Global construction uses the hilbert Class Field Artin Equiv mk0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ClassFieldConsequences/HilbertClassField.lean#L73-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ClassFieldConsequences/HilbertClassField.lean#L73-L81

import Mathlib
import Definitions.hex_f5.hex_f5.Def_GroundTheory_GlobalFields_ClassFieldConsequences_TrivialModulus
import Definitions.hex_6e.hex_e6.Def_GroundTheory_GlobalFields_ClassFieldConsequences_HilbertClassField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open IsDedekindDomain NumberField IntermediateField IdeleGroup SemiLocal
open GroundTheory.LocalField (restrictAb le_maximalAbelianExtension)
open scoped nonZeroDivisors
noncomputable section
universe u
variable (K : Type u) [Field K] [NumberField K] (Ω : Type u) [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]

theorem GroundTheory.Global.hilbertClassFieldArtinEquiv_mk0 (v : HeightOneSpectrum (𝓞 K))
    (w : HeightOneSpectrum (𝓞 (hilbertClassField K Ω))) [w.asIdeal.LiesOver v.asIdeal] :
    hilbertClassFieldArtinEquiv K Ω
        (ClassGroup.mk0 ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩) =
      arithFrobAt (𝓞 K) (hilbertClassField K Ω ≃ₐ[K] hilbertClassField K Ω) w.asIdeal := by sorry
