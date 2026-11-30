-- Prove2me | Theorems.hex_da.hex_eb.Thm_P2M_GroundTheory_Heights__Heights_LengthFiniteAlgebra_length_localization_quotient_a5622d7b17c9
-- name    : P2M_GroundTheory_Heights__Heights_LengthFiniteAlgebra_length_localization_quotient_a5622d7b17c9
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-25T03:28:34.970505+00:00
-- url     : https://prove2.me/theorems/daeb358d-7c73-432c-926b-96d7409847b5
-- title:
--   P2 M Ground Theory Heights  Heights Length Finite Algebra length localization quotient a5622d7b17c9: P2 M Ground Theory Heights  Heights Length Finite Algebra length localization quotient a5622d7b17c9
-- statement:
--   The P2 M Ground Theory Heights  Heights Length Finite Algebra length localization quotient a5622d7b17c9 construction uses the P2 M Ground Theory Heights  Heights Length Finite Algebra length localization quotient a5622d7b17c9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowForms/PLengthFiniteAlgebra.lean#L93-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowForms/PLengthFiniteAlgebra.lean#L93-L122

import Mathlib
import Definitions.hex_65.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_ChowForms_StatementsSectionOrder
import Definitions.hex_1b.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_ChowForms_PLengthFiniteAlgebra
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open IsLocalRing
noncomputable section
open GroundTheory.Heights₂.Heights.LengthFiniteAlgebra
variable {O B : Type} [CommRing O] [IsLocalRing O] [CommRing B] [Algebra O B]
omit [IsLocalRing O]

theorem P2M_GroundTheory_Heights__Heights_LengthFiniteAlgebra_length_localization_quotient_a5622d7b17c9 (I : Ideal B) (Q : Ideal (B ⧸ I)) [Q.IsMaximal] :
    Module.length O (Localization.AtPrime Q) =
      Module.length O (Localization.AtPrime (Q.comap (Ideal.Quotient.mk I)) ⧸
        I.map (algebraMap B (Localization.AtPrime (Q.comap (Ideal.Quotient.mk I))))) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LengthFiniteAlgebra».«length_localization_quotient» := P2M_GroundTheory_Heights__Heights_LengthFiniteAlgebra_length_localization_quotient_a5622d7b17c9
