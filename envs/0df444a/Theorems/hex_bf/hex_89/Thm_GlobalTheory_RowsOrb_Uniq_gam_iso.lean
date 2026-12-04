-- Prove2me | Theorems.hex_bf.hex_89.Thm_GlobalTheory_RowsOrb_Uniq_gam_iso
-- name    : GlobalTheory.RowsOrb.Uniq.gam_iso
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T07:22:10.245484+00:00
-- url     : https://prove2.me/theorems/bf8984f1-44a3-526d-950f-87a3d0ac9925
-- title:
--   Uniq: gam iso
-- statement:
--   The Uniq construction uses the gam iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RowsEqOfStabilizerConjugateLattices.lean#L138-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RowsEqOfStabilizerConjugateLattices.lean#L138-L157

import Mathlib
import Definitions.hex_a5.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HbApply
import Definitions.hex_63.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowsEqOfStabilizerConjugateLattices
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal Pointwise
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.LatticeGluingRadicals
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RowsOrb GlobalTheory.RowsOrb.Uniq
variable {K V : Type} [Field K] [StarRing K] [AddCommGroup V] [Module K V]
  {h : V →ₗ⋆[K] V →ₗ[K] K} {r : ℕ} {e fY f1 f2 : Fin r → V} {W : Submodule K V}

theorem GlobalTheory.RowsOrb.Uniq.gam_iso (hh : ∀ x y, star (h x y) = h y x) (hee : ∀ a b, h (e a) (e b) = 0)
    (hW : ∀ v ∈ W, ∀ a, h (e a) v = 0)
    (hff1 : ∀ a b, h (f1 a) (f1 b) = 0) (hd1 : ∀ a b, h (e a) (f1 b) = if a = b then 1 else 0)
    (hff2 : ∀ a b, h (f2 a) (f2 b) = 0) (hd2 : ∀ a b, h (e a) (f2 b) = if a = b then 1 else 0)
    (hcod : ∀ v, P h e fY (pi h e f1 v) ∈ W) (g : W ≃ₗ[K] W) (hg : ∀ x y : W, h (g x : V) (g y : V) = h x y)
    (x y : V) : h (gam h e fY f1 f2 W hcod g x) (gam h e fY f1 f2 W hcod g y) = h x y := by sorry
