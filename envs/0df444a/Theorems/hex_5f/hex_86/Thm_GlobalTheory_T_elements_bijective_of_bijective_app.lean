-- Prove2me | Theorems.hex_5f.hex_86.Thm_GlobalTheory_T_elements_bijective_of_bijective_app
-- name    : GlobalTheory.T.elements_bijective_of_bijective_app
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:34:33.331109+00:00
-- url     : https://prove2.me/theorems/5f86ba72-2c3c-5d98-b353-d584370205a2
-- title:
--   T: elements bijective of bijective app
-- statement:
--   The T construction uses the elements bijective of bijective app property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ElementsBijectiveOfBijectiveAppStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ElementsBijectiveOfBijectiveAppStatement.lean#L8-L9

import Mathlib
import Definitions.hex_a5.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ElementsBijectiveOfBijectiveApp
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_ed.hex_51.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ElementsBijectiveOfBijectiveAppStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.elements_bijective_of_bijective_app : ∀ {R : Type} [CommRing R] {C : Type u} [Category.{v} C] {E' E : C ⥤ Type t} (p : E' ⟶ E) (F : C ⥤ ModuleCat.{w} R), (∀ T, Function.Bijective (p.app T)) → ∀ n, Function.Bijective ((elMor p F).hom.f n) := by sorry
