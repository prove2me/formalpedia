-- Prove2me | Theorems.hex_4b.hex_82.Thm_GlobalTheory_EtC_ConnectedGlobalSections_nsmul_eq_up
-- name    : GlobalTheory.EtC.ConnectedGlobalSections.nsmul_eq_up
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T23:29:06.288716+00:00
-- url     : https://prove2.me/theorems/4b82e79c-ea20-5745-9fb7-031cdd2a7ff5
-- title:
--   Connected Global Sections: nsmul eq up
-- statement:
--   The Connected Global Sections construction uses the nsmul eq up property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HZeroPullbackTwistBijective.lean#L30-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HZeroPullbackTwistBijective.lean#L30-L32

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_d6.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCohomologyNegativeVanishingDegreeZeroStatement
import Definitions.hex_d1.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistSectionsLocallyGeneratedStatement
import Definitions.hex_34.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocallyIffAffineEtalePointCover
import Definitions.hex_f9.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSheafSectionsExtAndGlue
import Definitions.hex_e9.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HZeroPullbackTwistBijective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.ConnectedGlobalSections
variable {q : ℕ} [NeZero q] {i : ℤ}

theorem GlobalTheory.EtC.ConnectedGlobalSections.nsmul_eq_up {U : Scheme.{0}} (n : ℕ) (t : Sec (tw q i) U) : n • t = (ULift.up (n : ZMod q)) • t := by sorry
