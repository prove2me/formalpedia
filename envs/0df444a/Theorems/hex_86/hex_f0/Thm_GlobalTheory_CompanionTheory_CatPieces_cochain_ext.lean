-- Prove2me | Theorems.hex_86.hex_f0.Thm_GlobalTheory_CompanionTheory_CatPieces_cochain_ext
-- name    : GlobalTheory.CompanionTheory.CatPieces.cochain_ext
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:10:01.879525+00:00
-- url     : https://prove2.me/theorems/86f04025-72d7-5ebb-ba90-a8d4aadd64c6
-- title:
--   Cat Pieces: cochain ext
-- statement:
--   The Cat Pieces construction uses the cochain ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CochainExt.lean#L45-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CochainExt.lean#L45-L48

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

theorem GlobalTheory.CompanionTheory.CatPieces.cochain_ext (hc : ∀ {T T' : C}, (T ⟶ T') → c T = c T') {n : ℕ} {f f' : Cn F n}
    (h : ∀ i, (res F c i).pullC n f = (res F c i).pullC n f') : f = f' := by sorry
