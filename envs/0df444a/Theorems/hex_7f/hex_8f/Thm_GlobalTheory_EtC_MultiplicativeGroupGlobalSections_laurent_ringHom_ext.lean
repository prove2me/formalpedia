-- Prove2me | Theorems.hex_7f.hex_8f.Thm_GlobalTheory_EtC_MultiplicativeGroupGlobalSections_laurent_ringHom_ext
-- name    : GlobalTheory.EtC.MultiplicativeGroupGlobalSections.laurent_ringHom_ext
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-30T00:13:38.134561+00:00
-- url     : https://prove2.me/theorems/7f8f252b-c107-56dc-bc71-f22692b6b91b
-- title:
--   Multiplicative Group Global Sections: laurent ring Hom ext
-- statement:
--   The Multiplicative Group Global Sections construction uses the laurent ring Hom ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TateTwistCohomologyZeroLaurentSurjective.lean#L13-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TateTwistCohomologyZeroLaurentSurjective.lean#L13-L32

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
open LaurentPolynomial

theorem GlobalTheory.EtC.MultiplicativeGroupGlobalSections.laurent_ringHom_ext {R S : Type} [CommRing R] [CommRing S] {f g : LaurentPolynomial R →+* S}
    (hC : f.comp C = g.comp C) (hT : f (T 1) = g (T 1)) : f = g := by sorry
