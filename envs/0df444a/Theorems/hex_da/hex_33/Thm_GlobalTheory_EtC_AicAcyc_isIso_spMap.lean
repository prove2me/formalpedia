-- Prove2me | Theorems.hex_da.hex_33.Thm_GlobalTheory_EtC_AicAcyc_isIso_spMap
-- name    : GlobalTheory.EtC.AicAcyc.isIso_spMap
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T15:48:29.150635+00:00
-- url     : https://prove2.me/theorems/da336519-595c-541a-bfc3-f1f112890eb1
-- title:
--   Aic Acyc: is Iso sp Map
-- statement:
--   The Aic Acyc construction uses the is Iso sp Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbsolutelyIntegrallyClosedDomainTateTwistAcyclic.lean#L28-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbsolutelyIntegrallyClosedDomainTateTwistAcyclic.lean#L28-L31

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_e3.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StrictlyHenselianLocalRingAcyclicEverySheafStatement
import Definitions.hex_63.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAlgClosedFractionRingOfMonicPolynomialsHaveRooStatement
import Definitions.hex_28.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFieldMonicRootsTensorFractionRingStrictlyHenseStatement
import Definitions.hex_1b.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCohomologyLocalToGlobalRingMapIndEtaleStatement
import Definitions.hex_db.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCohomologyEquivalenceBasicPropertiesStatement
import Definitions.hex_f4.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShEqvTwStatement
import Definitions.hex_68.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStrictlyHenselianOfIsFieldMonicRootsStatement
import Definitions.hex_08.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistFinitaryStatement
import Definitions.hex_57.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsolutelyIntegrallyClosedDomainTateTwistAcyclic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex Simplicial TensorProduct GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.AicAcyc

theorem GlobalTheory.EtC.AicAcyc.isIso_spMap {A B : Type} [CommRing A] [CommRing B] (e : A ≃+* B) : IsIso (spMap (e : A →+* B)) := by sorry
