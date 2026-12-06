-- Prove2me | Theorems.hex_b0.hex_9f.Thm_GlobalTheory_VB_isFrame_of_basis_affine
-- name    : GlobalTheory.VB.isFrame_of_basis_affine
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:49:28.073658+00:00
-- url     : https://prove2.me/theorems/b09ffd10-86ea-5af8-8071-092c5fc191d8
-- title:
--   VB: is Frame of basis affine
-- statement:
--   The VB construction uses the is Frame of basis affine property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VectorBundleOfFreeStalks.lean#L27-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VectorBundleOfFreeStalks.lean#L27-L45

import Mathlib
import Definitions.hex_d5.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTorsionFreeOfForallExists
import Definitions.hex_d4.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VectorBundleOfFreeStalks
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
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.VB
open GlobalTheory GlobalTheory.VB

theorem GlobalTheory.VB.isFrame_of_basis_affine {X : Scheme.{0}} {F : X.Modules} [F.IsQuasicoherent]
    {U : X.Opens} (hU : IsAffineOpen U) {ι : Type} [Fintype ι]
    (b : Module.Basis ι Γ(X, U) Γ(F, U)) : IsFrame (F := F) (U := U) b := by sorry
