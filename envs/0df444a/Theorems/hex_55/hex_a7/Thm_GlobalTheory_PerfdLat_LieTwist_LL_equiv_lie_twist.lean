-- Prove2me | Theorems.hex_55.hex_a7.Thm_GlobalTheory_PerfdLat_LieTwist_LL_equiv_lie_twist
-- name    : GlobalTheory.PerfdLat.LieTwist.LL_equiv_lie_twist
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T21:10:56.496351+00:00
-- url     : https://prove2.me/theorems/55a7c02d-3533-5ab7-b220-89fe51c73aeb
-- title:
--   Lie Twist: LL equiv lie twist
-- statement:
--   The Lie Twist construction uses the LL equiv lie twist property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LLEquivLieTwist.lean#L109-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LLEquivLieTwist.lean#L109-L166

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

theorem GlobalTheory.PerfdLat.LieTwist.LL_equiv_lie_twist : ∀ (p : ℕ) [Fact p.Prime] (D : PrismData p) (S : CycPerfd p) (G : PDivGroup p S.R)
    (c : ConstTate (eps S) G), ∀ n,
    (∀ x ∈ H D c n, fontaineTheta S.R p (xiN S (n + 1)) • x ∈ H D c (n + 1)) ∧
    ∃ lam : G.Lie →+ LL D c n,
      (∀ (m : D.Cov G) (x : H D c n), (zeta S.ε 1 - 1) • piMap (fontaineTheta S.R p) _
          (fun j => (phiInv p S.R)^[n + 1] (coord D c m j)) = (zeta S.ε (n + 1) - 1) • (x : Fin G.height → S.R) →
        lam (D.toLie G m) = Submodule.Quotient.mk x) ∧
      ∀ s : S.R →+* S.R ⧸ Ideal.span {fontaineTheta S.R p (xiN S (n + 1))},
        (∀ a : Ainf p S.R, s (fontaineTheta S.R p a) =
          Ideal.Quotient.mk _ (fontaineTheta S.R p ((phiInv p S.R)^[n + 1] a))) →
        ∃ e : (ModuleCat.extendScalars s).obj (ModuleCat.of S.R G.Lie) ≃+ LL D c n, ∀ (r : S.R) (y : G.Lie),
          e ((Ideal.Quotient.mk _ r : S.R ⧸ Ideal.span {fontaineTheta S.R p (xiN S (n + 1))}) ⊗ₜ[S.R, s] y) =
            r • lam y := by sorry
