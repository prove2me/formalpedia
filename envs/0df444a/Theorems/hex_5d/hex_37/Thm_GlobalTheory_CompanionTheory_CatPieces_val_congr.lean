-- Prove2me | Theorems.hex_5d.hex_37.Thm_GlobalTheory_CompanionTheory_CatPieces_val_congr
-- name    : GlobalTheory.CompanionTheory.CatPieces.val_congr
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:10:02.809141+00:00
-- url     : https://prove2.me/theorems/5d37c3e9-7fd4-53ca-8662-4ab0636a776e
-- title:
--   Cat Pieces: val congr
-- statement:
--   The Cat Pieces construction uses the val congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CochainExt.lean#L29-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CochainExt.lean#L29-L33

import Mathlib
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_52.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CochainExt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Opposite CrystallineSemistableComparison CrystallineSemistableComparison.CH
universe w w' w'' t t' v u v' u' v'' u''
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CatPieces
variable {R : Type} [CommRing R] {C : Type u} [Category.{v} C] (F : C ⥤ ModuleCat.{w} R)
  {ι : Type t} (c : C → ι)
variable {c}
variable {F}

theorem GlobalTheory.CompanionTheory.CatPieces.val_congr {n : ℕ} (g : ∀ i, Cn ((ObjectProperty.ι (piece c i)) ⋙ F) n) {i j : ι} (e : i = j)
    (s : ComposableArrows C n) (h : ∀ k, piece c i (s.obj k)) (h' : ∀ k, piece c j (s.obj k)) :
    (g i (ObjectProperty.lift (piece c i) s h) : F.obj (s.obj (Fin.last n))) =
      g j (ObjectProperty.lift (piece c j) s h') := by sorry
