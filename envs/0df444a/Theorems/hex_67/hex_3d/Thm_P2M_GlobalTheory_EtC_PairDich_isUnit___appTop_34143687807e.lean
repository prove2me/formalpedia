-- Prove2me | Theorems.hex_67.hex_3d.Thm_P2M_GlobalTheory_EtC_PairDich_isUnit___appTop_34143687807e
-- name    : P2M_GlobalTheory_EtC_PairDich_isUnit___appTop_34143687807e
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:29:25.398753+00:00
-- url     : https://prove2.me/theorems/673d0fed-daa3-569f-bcb5-6d23f6ff1154
-- title:
--   P2 M Global Theory Et C Pair Dich is Unit   app Top 34143687807e: P2 M Global Theory Et C Pair Dich is Unit   app Top 34143687807e
-- statement:
--   The P2 M Global Theory Et C Pair Dich is Unit   app Top 34143687807e construction uses the P2 M Global Theory Et C Pair Dich is Unit   app Top 34143687807e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleLocalPairDichotomy.lean#L10-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleLocalPairDichotomy.lean#L10-L15

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_aa.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocallyIffAffineEtalePointCoverStatement
import Definitions.hex_a7.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalPairDichotomy
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open scoped TensorProduct
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.PairDich

theorem P2M_GlobalTheory_EtC_PairDich_isUnit___appTop_34143687807e {T : Scheme.{0}} (W : T.Opens) (E : Γ(T, ⊤)) (h : W ≤ T.basicOpen E) :
    IsUnit (W.ι.appTop E) := by sorry

alias «GlobalTheory».«EtC».«PairDich».«isUnit_ι_appTop» := P2M_GlobalTheory_EtC_PairDich_isUnit___appTop_34143687807e
