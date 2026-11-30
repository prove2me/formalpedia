-- Prove2me | Theorems.hex_bc.hex_2b.Thm_GlobalTheory_CompanionTheory_CechRowExact_cons_succ
-- name    : GlobalTheory.CompanionTheory.CechRowExact.cons_succ
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:24:58.497142+00:00
-- url     : https://prove2.me/theorems/bc2b87ed-ec6e-5a70-9e3e-1c069b9f3146
-- title:
--   Cech Row Exact: cons succ
-- statement:
--   The Cech Row Exact construction uses the cons succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CocycleZero.lean#L52-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CocycleZero.lean#L52-L58

import Mathlib
import Definitions.hex_dd.hex_39.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GlobalSerreRelations_CechAugRowU
import Definitions.hex_25.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CocycleZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CrystallineSemistableComparison CrystallineSemistableComparison.Pb
universe u v w
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CechRowExact
variable {R : Type} [CommRing R] {C : Type u} [Category.{v} C] (F : C ⥤ ModuleCat.{w} R)
  {ι : Type} (U : ι → ObjectProperty C)
variable {F U}

theorem GlobalTheory.CompanionTheory.CechRowExact.cons_succ {n : ℕ} (a : ι) (i : Fin (n + 1) → ι) (j : Fin (n + 1)) :
    (Fin.cons (α := fun _ => ι) a i : Fin (n + 2) → ι) ∘ j.succ.succAbove =
      Fin.cons (α := fun _ => ι) a (i ∘ j.succAbove) := by sorry
