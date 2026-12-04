-- Prove2me | Theorems.hex_b4.hex_d3.Thm_P2M_GlobalTheory_PerfdLat_LieTwist_red_of___eq_379d564ea4a8
-- name    : P2M_GlobalTheory_PerfdLat_LieTwist_red_of___eq_379d564ea4a8
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:02:31.929242+00:00
-- url     : https://prove2.me/theorems/b4d30012-fdae-5e71-b4ea-e89e3c7b21d8
-- title:
--   P2 M Global Theory Perfd Lat Lie Twist red of   eq 379d564ea4a8: P2 M Global Theory Perfd Lat Lie Twist red of   eq 379d564ea4a8
-- statement:
--   The P2 M Global Theory Perfd Lat Lie Twist red of   eq 379d564ea4a8 construction uses the P2 M Global Theory Perfd Lat Lie Twist red of   eq 379d564ea4a8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LLEquivLieTwist.lean#L87-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LLEquivLieTwist.lean#L87-L96

import Mathlib
import Definitions.hex_28.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrismaticDieudonnePerfdIff
import Definitions.hex_8b.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveRangeOfCompEqSmul
import Definitions.hex_ee.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZetaSubOneMemJacobson
import Definitions.hex_3d.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LLEquivLieTwist
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory WittVector TensorProduct GlobalTheory GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.Published GlobalTheory.PerfdLat
open scoped ChangeOfRings Pointwise
open GlobalTheory GlobalTheory.PerfdLat GlobalTheory.PerfdLat.LieTwist
variable {p : ℕ} [Fact p.Prime] (D : PrismData p) {S : CycPerfd p} {G : PDivGroup p S.R} (c : ConstTate (eps S) G)

theorem P2M_GlobalTheory_PerfdLat_LieTwist_red_of___eq_379d564ea4a8 (n : ℕ) {f m : D.Cov G} (h : D.φ S G.dual f = frobenius (xi S.ε) • m) :
    red D c n f = fontaineTheta S.R p (xiN S n) • red D c (n + 1) m := by sorry

alias «GlobalTheory».«PerfdLat».«LieTwist».«red_of_φ_eq» := P2M_GlobalTheory_PerfdLat_LieTwist_red_of___eq_379d564ea4a8
