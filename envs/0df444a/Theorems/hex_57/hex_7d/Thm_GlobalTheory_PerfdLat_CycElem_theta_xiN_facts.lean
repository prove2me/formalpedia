-- Prove2me | Theorems.hex_57.hex_7d.Thm_GlobalTheory_PerfdLat_CycElem_theta_xiN_facts
-- name    : GlobalTheory.PerfdLat.CycElem.theta_xiN_facts
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T20:56:32.356342+00:00
-- url     : https://prove2.me/theorems/577dd20a-1d50-547c-b586-d55b6e539c16
-- title:
--   Cyc Elem: theta xi N facts
-- statement:
--   The Cyc Elem construction uses the theta xi N facts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ZetaSubOneMemJacobson.lean#L128-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ZetaSubOneMemJacobson.lean#L128-L140

import Mathlib
import Definitions.hex_28.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrismaticDieudonnePerfdIff
import Definitions.hex_ee.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZetaSubOneMemJacobson
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory WittVector GlobalTheory GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.Published GlobalTheory.PerfdLat
open scoped ChangeOfRings Pointwise
open GlobalTheory GlobalTheory.PerfdLat GlobalTheory.PerfdLat.CycElem
variable {p : ℕ} [Fact p.Prime] (S : CycPerfd p)

theorem GlobalTheory.PerfdLat.CycElem.theta_xiN_facts : ∀ (p : ℕ) [Fact p.Prime] (S : CycPerfd p) (n : ℕ),
    (∀ a : Ainf p S.R, fontaineTheta S.R p ((phiInv p S.R)^[n] a) ^ p ^ n - fontaineTheta S.R p a ∈
      Ideal.span {(p : S.R)}) ∧
    (∃ u : (S.R)ˣ, fontaineTheta S.R p (xiN S (n + 1)) ^ p ^ (n + 1) = u * (p : S.R)) ∧
    IsSMulRegular S.R (fontaineTheta S.R p (xiN S (n + 1))) ∧
    ∃ s : S.R →+* S.R ⧸ Ideal.span {fontaineTheta S.R p (xiN S (n + 1))}, ∀ a : Ainf p S.R,
      s (fontaineTheta S.R p a) = Ideal.Quotient.mk _ (fontaineTheta S.R p ((phiInv p S.R)^[n + 1] a)) := by sorry
