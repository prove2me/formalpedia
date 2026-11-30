-- Prove2me | Theorems.hex_bd.hex_74.Thm_GlobalTheory_CompanionTheory_NatCoh_d_eq
-- name    : GlobalTheory.CompanionTheory.NatCoh.d_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:07:45.783+00:00
-- url     : https://prove2.me/theorems/bd747bad-3e6c-51e7-be20-58f85f2c4c43
-- title:
--   Nat Coh: d eq
-- statement:
--   The Nat Coh construction uses the d eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CochainDegreeZeroSubsingleton.lean#L227-L245
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CochainDegreeZeroSubsingleton.lean#L227-L245

import Mathlib
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_71.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CochainDegreeZeroSubsingleton
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Polynomial CrystallineSemistableComparison CrystallineSemistableComparison.CH
universe w w' v u v' u' v'' u''
open GlobalTheory.CatH (face toLast)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NatCoh
variable {R : Type} [CommRing R] (N : Mn ⥤ ModuleCat.{w} R)

theorem GlobalTheory.CompanionTheory.NatCoh.d_eq {n : ℕ} (f : Ch n → Vv N) (s : Ch (n + 1)) :
    (d N n (f : Cn N n) s : Vv N) = dp N f s + (-1 : ℤ) ^ (n + 1) • gp N (len s) (f (face (Fin.last (n + 1)) s)) := by sorry
