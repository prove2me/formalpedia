-- Prove2me | Theorems.hex_68.hex_7c.Thm_GlobalTheory_EtC_CupAssoc_secMap_id
-- name    : GlobalTheory.EtC.CupAssoc.secMap_id
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-30T00:38:15.299477+00:00
-- url     : https://prove2.me/theorems/687cdcbf-8705-5cb8-a24f-f095a1b1da1f
-- title:
--   Cup Assoc: sec Map id
-- statement:
--   The Cup Assoc construction uses the sec Map id property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TateTwistCupProductAssoc.lean#L30-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TateTwistCupProductAssoc.lean#L30-L31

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
import Theorems.hex_fd.hex_78.Thm_GlobalTheory_EtC_TwMul_secMap_id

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

theorem GlobalTheory.EtC.CupAssoc.secMap_id {R : Type} [CommRing R] (K : Cx R) (s : ℤ) {U : Scheme.{0}} (x : Sec (K.X s) U) :
    Sec.map (HomologicalComplex.Hom.f (𝟙 K) s) x = x := by sorry
