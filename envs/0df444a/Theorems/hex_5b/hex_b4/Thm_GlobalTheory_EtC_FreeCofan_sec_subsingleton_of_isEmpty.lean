-- Prove2me | Theorems.hex_5b.hex_b4.Thm_GlobalTheory_EtC_FreeCofan_sec_subsingleton_of_isEmpty
-- name    : GlobalTheory.EtC.FreeCofan.sec_subsingleton_of_isEmpty
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T14:48:29.960149+00:00
-- url     : https://prove2.me/theorems/5bb427ab-23e0-5399-96b5-13af9cd601f6
-- title:
--   Free Cofan: sec subsingleton of is Empty
-- statement:
--   The Free Cofan construction uses the sec subsingleton of is Empty property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FreeEtaleSheafPresheafOverCoproductEqSum.lean#L51-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FreeEtaleSheafPresheafOverCoproductEqSum.lean#L51-L58

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_ec.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FreeEtaleModuleSheafHomEquivNaturalSectionsStatement
import Definitions.hex_5a.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleModuleSheafSectionsCoprodBijectiveStatement
import Definitions.hex_55.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FreeEtaleSheafPresheafOverCoproductEqSum
import Theorems.hex_0b.hex_ac.Thm_GlobalTheory_EtC_sec_subsingleton_of_isEmpty

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex Simplicial TensorProduct GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.FreeCofan

theorem GlobalTheory.EtC.FreeCofan.sec_subsingleton_of_isEmpty {R : Type} [CommRing R] (G : Shv R) (W : Scheme.{0}) [IsEmpty W] :
    Subsingleton (Sec G W) := by sorry
