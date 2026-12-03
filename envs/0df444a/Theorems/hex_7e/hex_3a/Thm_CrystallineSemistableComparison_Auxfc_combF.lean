-- Prove2me | Theorems.hex_7e.hex_3a.Thm_CrystallineSemistableComparison_Auxfc_combF
-- name    : CrystallineSemistableComparison.Auxfc.combF
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T06:52:12.042178+00:00
-- url     : https://prove2.me/theorems/7e3a2fc2-51ba-5bb2-8013-a782d0b8a5bc
-- title:
--   Auxfc: comb F
-- statement:
--   The Auxfc construction uses the comb F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/CechPairings/FaceMapCompSuccAboveCastSucc.lean#L250-L283
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/CechPairings/FaceMapCompSuccAboveCastSucc.lean#L250-L283

import Mathlib
import Definitions.hex_74.hex_b2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_CechAugRow
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_92.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PiHBijective
import Definitions.hex_52.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CochainExt
import Definitions.hex_ed.hex_51.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ElementsBijectiveOfBijectiveAppStatement
import Definitions.hex_29.hex_60.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InitialObjectAugmentedResolutionStatement
import Definitions.hex_85.hex_8c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_FaceMapCompSuccAboveCastSucc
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
open GlobalTheory.CatH (face toLast)
universe w w' w'' t t' v u v' u' v'' u''
open CrystallineSemistableComparison CrystallineSemistableComparison.Auxfc
variable {R R' : Type} [CommRing R] [CommRing R'] {σ : R →+* R'} {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']
  {F : C ⥤ ModuleCat.{w} R} {F' : C' ⥤ ModuleCat.{w'} R'}

theorem CrystallineSemistableComparison.Auxfc.combF {M : Type*} [AddCommGroup M] (n : ℕ) (T : (Fin (n+2) → Fin (n+2)) → (Fin (n+2) → Fin 2) → M) :
    ∑ j : Fin (n+2), ∑ i : Fin (n+1), (-1:ℤ)^(j:ℕ) • (-1:ℤ)^(i:ℕ) • T (j.succAbove ∘ i.predAbove) (bb i) +
    ∑ i : Fin (n+2), ∑ k : Fin (n+3), (-1:ℤ)^(i:ℕ) • (-1:ℤ)^(k:ℕ) • T (i.predAbove ∘ k.succAbove) (bb i ∘ k.succAbove) =
    T id (fun _ => 1) - T id (fun _ => 0) := by sorry
