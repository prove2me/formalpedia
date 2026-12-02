-- Prove2me | Theorems.hex_d3.hex_6e.Thm_GlobalTheory_CompanionTheory_EtaleChernClass_u_congr
-- name    : GlobalTheory.CompanionTheory.EtaleChernClass.u_congr
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T10:27:19.343899+00:00
-- url     : https://prove2.me/theorems/d36e4013-6ad5-5bf3-9661-fd0542903c97
-- title:
--   Etale Chern Class: u congr
-- statement:
--   The Etale Chern Class construction uses the u congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EtaleChernClassEqKummerClass.lean#L48-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EtaleChernClassEqKummerClass.lean#L48-L51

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

theorem GlobalTheory.CompanionTheory.EtaleChernClass.u_congr {X : Scheme.{0}} (D : LineData X) {V : Scheme.{0}} {a a' b b' : V ⟶ D.Y}
    (h : a ≫ D.f = b ≫ D.f) (h' : a' ≫ D.f = b' ≫ D.f) (ha : a = a') (hb : b = b') :
    D.u a b h = D.u a' b' h' := by sorry
