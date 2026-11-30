-- Prove2me | Theorems.hex_65.hex_4e.Thm_GlobalTheory_EtC_MultiplicativeGroupGlobalSections_pull_spMap_id
-- name    : GlobalTheory.EtC.MultiplicativeGroupGlobalSections.pull_spMap_id
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-30T00:13:38.973475+00:00
-- url     : https://prove2.me/theorems/654e74b3-1e77-53f3-a4a0-0c3685a40c0a
-- title:
--   Multiplicative Group Global Sections: pull sp Map id
-- statement:
--   The Multiplicative Group Global Sections construction uses the pull sp Map id property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TateTwistCohomologyZeroLaurentSurjective.lean#L34-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TateTwistCohomologyZeroLaurentSurjective.lean#L34-L39

import Mathlib
import Definitions.hex_e3.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullSpMapComp
import Definitions.hex_c0.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicPrimitiveVectorCompactRescale
import Definitions.hex_e9.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HZeroPullbackTwistBijective
import Definitions.hex_a6.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistCohomologyZeroLaurentSurjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.MultiplicativeGroupGlobalSections

theorem GlobalTheory.EtC.MultiplicativeGroupGlobalSections.pull_spMap_id (q : ℕ) (A : Type) [CommRing A] (n i : ℤ) (x : Ht q (sp A) n i) :
    pull _ (spMap (RingHom.id A)) _ n x = x := by sorry
