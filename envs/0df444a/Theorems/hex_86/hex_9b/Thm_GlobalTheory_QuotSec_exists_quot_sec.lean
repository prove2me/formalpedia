-- Prove2me | Theorems.hex_86.hex_9b.Thm_GlobalTheory_QuotSec_exists_quot_sec
-- name    : GlobalTheory.QuotSec.exists_quot_sec
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:51:15.502266+00:00
-- url     : https://prove2.me/theorems/869b8c07-97ab-42a2-a958-909dfd68d6f8
-- title:
--   Quot Sec: exists quot sec
-- statement:
--   The Quot Sec construction uses the exists quot sec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PowerPullbackSectionExists.lean#L66-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PowerPullbackSectionExists.lean#L66-L100

import Definitions.hex_9b.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WchartCompLe
import Definitions.hex_99.hex_e4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocal
import Definitions.hex_05.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowerPullbackSectionExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.EndLoc
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Out
open GlobalTheory.HomFixMat
noncomputable section
open GlobalTheory GlobalTheory.QuotSec
variable {X : Scheme.{0}}

theorem GlobalTheory.QuotSec.exists_quot_sec (P Q : LB X) (hP : P.IsLB) (hQ : Q.IsLB) (a : ∀ p₁ q, Γ(X, P.U p₁ ⊓ Q.U q)ˣ)
    (ha : GenRel P Q a) (σ : LB.Sec P) :
    ∃ s : LB.Sec Q, ∀ p₁ q, rs (inf_le_left : P.U p₁ ⊓ Q.U q ≤ P.U p₁) (σ.f p₁) =
      ((a p₁ q : Γ(X, P.U p₁ ⊓ Q.U q)ˣ) : Γ(X, P.U p₁ ⊓ Q.U q)) *
        rs (inf_le_right : P.U p₁ ⊓ Q.U q ≤ Q.U q) (s.f q) := by sorry
