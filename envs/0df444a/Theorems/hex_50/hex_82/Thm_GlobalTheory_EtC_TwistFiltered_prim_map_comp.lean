-- Prove2me | Theorems.hex_50.hex_82.Thm_GlobalTheory_EtC_TwistFiltered_prim_map_comp
-- name    : GlobalTheory.EtC.TwistFiltered.prim_map_comp
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T10:39:44.88702+00:00
-- url     : https://prove2.me/theorems/50822be9-9dbc-5b91-ad61-19c02dc9cd7a
-- title:
--   Twist Filtered: prim map comp
-- statement:
--   The Twist Filtered construction uses the prim map comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TateTwistRingFunctorPreservesFilteredColimits.lean#L32-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TateTwistRingFunctorPreservesFilteredColimits.lean#L32-L35

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_ad.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PreservesFilteredColimitsModuleCatIffForgetIffElStatement
import Definitions.hex_7b.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsuppMapDomainEqZeroAtFilteredStageStatement
import Definitions.hex_60.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CyclotomicPrimitiveRootsFilteredColimitStatement
import Definitions.hex_9d.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistRingFunctorPreservesFilteredColimits
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex TensorProduct GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.TwistFiltered

theorem GlobalTheory.EtC.TwistFiltered.prim_map_comp {q : ℕ} {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (f : A →+* B) (g : B →+* C) :
    Prim.map (q := q) g ∘ Prim.map f = Prim.map (g.comp f) := by sorry
