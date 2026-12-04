-- Prove2me | Theorems.hex_9f.hex_08.Thm_GlobalTheory_VB_Summand_isFrame_of_affine_basis
-- name    : GlobalTheory.VB.Summand.isFrame_of_affine_basis
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T09:20:48.792529+00:00
-- url     : https://prove2.me/theorems/9f08f476-d100-58d5-b79c-ce4ad48bf93e
-- title:
--   Summand: is Frame of affine basis
-- statement:
--   The Summand construction uses the is Frame of affine basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFrameOfProjective.lean#L30-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFrameOfProjective.lean#L30-L47

import Mathlib
import Definitions.hex_d5.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTorsionFreeOfForallExists
import Definitions.hex_43.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrameOfProjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.VB
open GlobalTheory.Twist (resM resM_resM resM_self)
open GlobalTheory GlobalTheory.VB GlobalTheory.VB.Summand
variable {X : Scheme.{0}} {F G : X.Modules} {U : X.Opens}

theorem GlobalTheory.VB.Summand.isFrame_of_affine_basis [G.IsQuasicoherent] (hU : IsAffineOpen U) {ι : Type} [Fintype ι]
    (b : Module.Basis ι Γ(X, U) Γ(G, U)) : IsFrame (F := G) (U := U) b := by sorry
