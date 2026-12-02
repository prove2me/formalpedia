-- Prove2me | Theorems.hex_be.hex_f2.Thm_GlobalTheory_EtC_isLocallySurjective_of_section
-- name    : GlobalTheory.EtC.isLocallySurjective_of_section
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T10:24:51.748259+00:00
-- url     : https://prove2.me/theorems/bef26204-82a8-5180-9612-b666a658313d
-- title:
--   Et C: is Locally Surjective of section
-- statement:
--   The Et C construction uses the is Locally Surjective of section property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocallySurjectiveEtaleSectionBaseChange.lean#L19-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocallySurjectiveEtaleSectionBaseChange.lean#L19-L22

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_df.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocallySurjectiveEtaleSectionBaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex TensorProduct GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC

theorem GlobalTheory.EtC.isLocallySurjective_of_section {P Q : PSh} (f : P ⟶ Q) (s : Q ⟶ P) (h : s ≫ f = 𝟙 Q) :
    Presheaf.IsLocallySurjective Scheme.etaleTopology.{0} f := by sorry
