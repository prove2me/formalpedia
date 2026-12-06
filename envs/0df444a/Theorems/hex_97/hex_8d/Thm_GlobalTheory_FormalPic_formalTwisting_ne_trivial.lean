-- Prove2me | Theorems.hex_97.hex_8d.Thm_GlobalTheory_FormalPic_formalTwisting_ne_trivial
-- name    : GlobalTheory.FormalPic.formalTwisting_ne_trivial
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T12:04:09.597195+00:00
-- url     : https://prove2.me/theorems/978dc590-736b-5832-abf7-9e9d616df62c
-- title:
--   Formal Pic: formal Twisting ne trivial
-- statement:
--   The Formal Pic construction uses the formal Twisting ne trivial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/FormalTwistingNeTrivial.lean#L318-L327
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/FormalTwistingNeTrivial.lean#L318-L327

import Mathlib
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_e2.hex_16.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToNatLengthEqRangeAddRange
import Definitions.hex_30.hex_bb.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsFormOfEqRatioPowMul
import Definitions.hex_73.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FormalTwistingNeTrivial
import Theorems.hex_16.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ArcWit_baseChange

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CechPic GlobalTheory.Vert
open GlobalTheory GlobalTheory.FormalPic
variable {X : ℕ → Scheme.{0}} (i : ∀ e, X e ⟶ X (e + 1))
variable {i}
variable {Y Y' : Scheme.{0}} (q : ∀ e, X e ⟶ Y) (hq : ∀ e, i e ≫ q (e + 1) = q e)
open GlobalTheory.ProjSpace
variable {R : Type} [CommRing R] (I : Ideal R) (N : ℕ)

theorem GlobalTheory.FormalPic.formalTwisting_ne_trivial (hI : I ≠ ⊤) : fcls (formalTwistingSheaf I (N + 1)) ≠
    fpull (X := fun e => PSpace (R ⧸ I ^ (e + 1)) (N + 1)) (fun e => baseChange (N + 1) (Ideal.Quotient.mk (I ^ (e + 1))))
      (projTrans_comp I (N + 1)) 0 := by sorry
