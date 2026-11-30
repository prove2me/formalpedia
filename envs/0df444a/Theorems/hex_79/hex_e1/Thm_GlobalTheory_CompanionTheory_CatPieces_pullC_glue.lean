-- Prove2me | Theorems.hex_79.hex_e1.Thm_GlobalTheory_CompanionTheory_CatPieces_pullC_glue
-- name    : GlobalTheory.CompanionTheory.CatPieces.pullC_glue
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:10:10.189491+00:00
-- url     : https://prove2.me/theorems/79e17f68-3c8a-57ec-b39b-cb215b57975b
-- title:
--   Cat Pieces: pull C glue
-- statement:
--   The Cat Pieces construction uses the pull C glue property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CochainExt.lean#L35-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CochainExt.lean#L35-L40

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

theorem GlobalTheory.CompanionTheory.CatPieces.pullC_glue (hc : ∀ {T T' : C}, (T ⟶ T') → c T = c T') {n : ℕ}
    (g : ∀ i, Cn ((ObjectProperty.ι (piece c i)) ⋙ F) n) (i : ι) :
    (res F c i).pullC n (glue hc g) = g i := by sorry
