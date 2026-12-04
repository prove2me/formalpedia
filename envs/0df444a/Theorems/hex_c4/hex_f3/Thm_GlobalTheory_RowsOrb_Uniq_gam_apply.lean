-- Prove2me | Theorems.hex_c4.hex_f3.Thm_GlobalTheory_RowsOrb_Uniq_gam_apply
-- name    : GlobalTheory.RowsOrb.Uniq.gam_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T01:08:04.036268+00:00
-- url     : https://prove2.me/theorems/c4f3a8c3-bfd3-539d-99fb-ca01e3fe1428
-- title:
--   Uniq: gam apply
-- statement:
--   The Uniq construction uses the gam apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RowsEqOfStabilizerConjugateLattices.lean#L130-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RowsEqOfStabilizerConjugateLattices.lean#L130-L133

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

theorem GlobalTheory.RowsOrb.Uniq.gam_apply (hcod : ∀ v, P h e fY (pi h e f1 v) ∈ W) (g : W ≃ₗ[K] W) (v : V) :
    gam h e fY f1 f2 W hcod g v = ∑ a, h (f1 a) v • e a + ∑ a, h (e a) v • f2 a +
      P h e f2 (g (LinearMap.codRestrict W (P h e fY ∘ₗ pi h e f1) hcod v) : V) := by sorry
