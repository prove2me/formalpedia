-- Prove2me | Theorems.hex_52.hex_76.Thm_GlobalTheory_CompanionTheory_EtaleChernClass_d_one_apply
-- name    : GlobalTheory.CompanionTheory.EtaleChernClass.d_one_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T10:27:21.776258+00:00
-- url     : https://prove2.me/theorems/5276bba7-12c1-5510-91a8-045603a29873
-- title:
--   Etale Chern Class: d one apply
-- statement:
--   The Etale Chern Class construction uses the d one apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EtaleChernClassEqKummerClass.lean#L26-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EtaleChernClassEqKummerClass.lean#L26-L36

import Mathlib
import Definitions.hex_37.hex_b9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_FirstChernCompatibleSystem
import Definitions.hex_ac.hex_13.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EtaleChernClassEqKummerClass
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry Opposite CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.E GlobalTheory.EtC
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EtaleChernClass
open GlobalTheory.CatH (face toLast)
universe w
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] (F : C ⥤ ModuleCat.{w} R)

theorem GlobalTheory.CompanionTheory.EtaleChernClass.d_one_apply (f : Cn F 1) (s : ComposableArrows C 2) :
    d F 1 f s = (show F.obj (s.obj (Fin.last 2)) from f (face 0 s)) - (show F.obj (s.obj (Fin.last 2)) from f (face 1 s)) +
      (show F.obj (s.obj (Fin.last 2)) from (F.map (s.map' 1 2)).hom (f (face 2 s))) := by sorry
