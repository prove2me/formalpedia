-- Prove2me | Theorems.hex_65.hex_da.Thm_GlobalTheory_EtC_ExcisionNat_exSC_shortExact
-- name    : GlobalTheory.EtC.ExcisionNat.exSC_shortExact
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-30T01:27:40.614877+00:00
-- url     : https://prove2.me/theorems/65daeb8f-2e93-494c-a82e-2f32af854d8d
-- title:
--   Excision Nat: ex SC short Exact
-- statement:
--   The Excision Nat construction uses the ex SC short Exact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MayerVietorisExactEtale.lean#L50-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MayerVietorisExactEtale.lean#L50-L55

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_89.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AwayHomCompAlgebraMap
import Definitions.hex_a5.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HypercohomologyLongExactFirstOfInjective
import Definitions.hex_55.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HypercohomologyPullbackBiprodInlInrBijective
import Definitions.hex_29.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HypercohomologyPullbackPushforwardFunctorial
import Definitions.hex_92.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FreeEtaleSheafExcisionShortExactStatement
import Definitions.hex_1d.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChainComplexExactSquare
import Definitions.hex_ac.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MayerVietorisExactEtale
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC GlobalTheory.AffineCurveNbhd
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.ExcisionNat

theorem GlobalTheory.EtC.ExcisionNat.exSC_shortExact (R : Type) [CommRing R] (A A' : Type) [CommRing A] [CommRing A'] [Algebra A A']
    [Algebra.Etale A A'] (f : A) (hN : IsNbhd A A' f) : (exSC R A A' f).ShortExact := by sorry
