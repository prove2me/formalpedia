-- Prove2me | Theorems.hex_9f.hex_42.Thm_GlobalTheory_HomFixUniq_psi_unique
-- name    : GlobalTheory.HomFixUniq.psi_unique
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:57:29.176179+00:00
-- url     : https://prove2.me/theorems/9f42c2a5-6b0e-5e80-9e95-d982d490c397
-- title:
--   Hom Fix Uniq: psi unique
-- statement:
--   The Hom Fix Uniq construction uses the psi unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsoLBCover.lean#L15-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsoLBCover.lean#L15-L23

import Mathlib
import Definitions.hex_9b.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WchartCompLe
import Definitions.hex_cb.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsoLBCover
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
noncomputable section
open GlobalTheory GlobalTheory.HomFixUniq
open GlobalTheory.HomFixMat

theorem GlobalTheory.HomFixUniq.psi_unique {Rg : Type} [CommRing Rg] {A : Over (Sp Rg)} [GrpObj A] {X : Scheme.{0}} (ψ ψ₂ : X ⟶ (topS Rg ⊗ A).left)
    (h : ψ ≫ (snd (topS Rg) A).left = ψ₂ ≫ (snd (topS Rg) A).left) : ψ = ψ₂ := by sorry
