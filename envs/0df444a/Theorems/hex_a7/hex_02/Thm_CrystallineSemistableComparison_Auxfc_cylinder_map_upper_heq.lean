-- Prove2me | Theorems.hex_a7.hex_02.Thm_CrystallineSemistableComparison_Auxfc_cylinder_map_upper_heq
-- name    : CrystallineSemistableComparison.Auxfc.cylinder_map_upper_heq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T06:52:11.185525+00:00
-- url     : https://prove2.me/theorems/a7028399-c168-58bc-985a-e58e9d2e93a7
-- title:
--   Auxfc: cylinder map upper heq
-- statement:
--   The Auxfc construction uses the cylinder map upper heq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/CechPairings/FaceMapCompSuccAboveCastSucc.lean#L150-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/CechPairings/FaceMapCompSuccAboveCastSucc.lean#L150-L152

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

theorem CrystallineSemistableComparison.Auxfc.cylinder_map_upper_heq {G G' : C' ⥤ C} (η : G ⟶ G') {T T' : C'} (f : T ⟶ T') {b b' : Fin 2} (g : b ⟶ b')
    (hb : b = 1) (hb' : b' = 1) : HEq ((Th η).map ((f, g) : (T, b) ⟶ (T', b'))) (G'.map f) := by sorry
