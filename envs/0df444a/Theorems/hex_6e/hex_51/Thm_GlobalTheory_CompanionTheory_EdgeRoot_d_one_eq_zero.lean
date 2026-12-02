-- Prove2me | Theorems.hex_6e.hex_51.Thm_GlobalTheory_CompanionTheory_EdgeRoot_d_one_eq_zero
-- name    : GlobalTheory.CompanionTheory.EdgeRoot.d_one_eq_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T10:27:21.408692+00:00
-- url     : https://prove2.me/theorems/6e51c28c-b8c5-5c30-b0ad-2aadcb8980b3
-- title:
--   Edge Root: d one eq zero
-- statement:
--   The Edge Root construction uses the d one eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KapOneEqTwGen.lean#L31-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KapOneEqTwGen.lean#L31-L36

import Mathlib
import Definitions.hex_37.hex_b9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_FirstChernCompatibleSystem
import Definitions.hex_f5.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KapOneEqTwGen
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EdgeRoot

theorem GlobalTheory.CompanionTheory.EdgeRoot.d_one_eq_zero {C : Type 1} [Category.{0} C] {R : Type} [CommRing R] (A : C ⥤ CommAlgCat.{0} R) :
    d (modF A) 0 (fun s => (1 : A.obj (s.obj (Fin.last 0)))) = 0 := by sorry
