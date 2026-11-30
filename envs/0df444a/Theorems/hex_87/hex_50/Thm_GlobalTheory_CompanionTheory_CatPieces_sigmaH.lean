-- Prove2me | Theorems.hex_87.hex_50.Thm_GlobalTheory_CompanionTheory_CatPieces_sigmaH
-- name    : GlobalTheory.CompanionTheory.CatPieces.sigmaH
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:15:30.422266+00:00
-- url     : https://prove2.me/theorems/8750d818-da29-4280-bfd8-bec218aeff5a
-- title:
--   Cat Pieces: sigma H
-- statement:
--   The Cat Pieces construction uses the sigma H property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CochainExt.lean#L60-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CochainExt.lean#L60-L101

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
open GlobalTheory.CompanionTheory.CatPieces

theorem GlobalTheory.CompanionTheory.CatPieces.sigmaH {R : Type} [CommRing R] {C : Type u} [Category.{v} C] (F : C ⥤ ModuleCat.{w} R) {ι : Type t} (c : C → ι) (hc : ∀ {T T' : C}, (T ⟶ T') → c T = c T') (n : ℕ) : Function.Bijective fun (x : H F n) (i : ι) => (Mor.restrict F (ObjectProperty.ι fun T => c T = i)).pull n x := by sorry
