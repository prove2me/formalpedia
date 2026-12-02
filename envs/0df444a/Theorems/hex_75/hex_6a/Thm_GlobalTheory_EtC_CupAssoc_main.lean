-- Prove2me | Theorems.hex_75.hex_6a.Thm_GlobalTheory_EtC_CupAssoc_main
-- name    : GlobalTheory.EtC.CupAssoc.main
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T18:10:12.214357+00:00
-- url     : https://prove2.me/theorems/756ad86a-eb55-5853-b17f-cc9399da623a
-- title:
--   Cup Assoc: main
-- statement:
--   The Cup Assoc construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TateTwistCupProductAssoc.lean#L33-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TateTwistCupProductAssoc.lean#L33-L87

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_29.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HypercohomologyPullbackPushforwardFunctorial
import Definitions.hex_79.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CupProductAssocOfPairingAssocStatement
import Definitions.hex_96.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CupProductNaturalInSheafComplexPairingStatement
import Definitions.hex_a9.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsTensorEtaleSheafComplexPairingStatement
import Definitions.hex_2b.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSheafComplexPairingTensorAssocDescStatement
import Definitions.hex_69.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTateTwistResolutionTensorFlatStatement
import Definitions.hex_94.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTensorUniversalPropertyStatement
import Definitions.hex_83.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistResolutionPairingSpecAndCupUniqueStatement
import Definitions.hex_d6.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistResolutionMapExistsUniqueHomotopyStatement
import Definitions.hex_89.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistCupProductAssoc
import Theorems.hex_77.hex_f1.Thm_GlobalTheory_EtC_SubSub_main
import Theorems.hex_62.hex_bc.Thm_GlobalTheory_EtC_TensLocBij_main
import Theorems.hex_68.hex_03.Thm_GlobalTheory_EtC_TwPairUniq_main
import Theorems.hex_90.hex_a8.Thm_GlobalTheory_EtC_ZcFun_main

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.CupAssoc

theorem GlobalTheory.EtC.CupAssoc.main : ∀ (q : ℕ) [NeZero q] (E : Spc) {n m k i j l : ℤ} (a : Ht q E n i) (b : Ht q E m j) (c : Ht q E k l),
    cup q (cup q a b) c = (cup q a (cup q b c)).cast (by ring) (by ring) := by sorry
