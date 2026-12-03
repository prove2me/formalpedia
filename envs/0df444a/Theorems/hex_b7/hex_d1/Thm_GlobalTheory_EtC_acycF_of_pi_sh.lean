-- Prove2me | Theorems.hex_b7.hex_d1.Thm_GlobalTheory_EtC_acycF_of_pi_sh
-- name    : GlobalTheory.EtC.acycF_of_pi_sh
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T00:30:42.982569+00:00
-- url     : https://prove2.me/theorems/b7d17aa5-75f5-5abb-be31-4e8729d2ee98
-- title:
--   Et C: acyc F of pi sh
-- statement:
--   The Et C construction uses the acyc F of pi sh property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AcycFOfPiSh.lean#L11-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AcycFOfPiSh.lean#L11-L22

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_e3.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StrictlyHenselianLocalRingAcyclicEverySheafStatement
import Definitions.hex_ca.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSpaceCohomologyCoprodSchemesBijectiveStatement
import Definitions.hex_c6.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecPiCofanIsColimitOfRingEquivStatement
import Definitions.hex_c6.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AcycFOfPiSh
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex Simplicial TensorProduct GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC

theorem GlobalTheory.EtC.acycF_of_pi_sh : ∀ (R : Type) [CommRing R] (F : Shv R) (ι : Type) [Finite ι] (T : ι → Type)
    [∀ i, CommRing (T i)] (B : Type) [CommRing B], Nonempty (B ≃+* (∀ i, T i)) → (∀ i, SH (T i)) →
    AcycF R (sp B) F := by sorry
