-- Prove2me | Theorems.hex_be.hex_96.Thm_GlobalTheory_EtC_isLocallySurjective_of_isPullback
-- name    : GlobalTheory.EtC.isLocallySurjective_of_isPullback
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T10:25:01.721397+00:00
-- url     : https://prove2.me/theorems/be969f94-7524-503f-abf2-67a57ee69591
-- title:
--   Et C: is Locally Surjective of is Pullback
-- statement:
--   The Et C construction uses the is Locally Surjective of is Pullback property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocallySurjectiveEtaleSectionBaseChange.lean#L24-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocallySurjectiveEtaleSectionBaseChange.lean#L24-L34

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

theorem GlobalTheory.EtC.isLocallySurjective_of_isPullback {P Q P' Q' : PSh} (a : P' ⟶ P) (f' : P' ⟶ Q')
    (f : P ⟶ Q) (b : Q' ⟶ Q) (hpb : IsPullback a f' f b)
    (hf : Presheaf.IsLocallySurjective Scheme.etaleTopology.{0} f) :
    Presheaf.IsLocallySurjective Scheme.etaleTopology.{0} f' := by sorry
