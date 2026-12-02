-- Prove2me | Theorems.hex_d3.hex_b9.Thm_GlobalTheory_CompanionTheory_EtaleChernClass_close_sum
-- name    : GlobalTheory.CompanionTheory.EtaleChernClass.close_sum
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T10:27:19.788416+00:00
-- url     : https://prove2.me/theorems/d3b98f8e-eeab-595f-a16d-33ab732501c8
-- title:
--   Etale Chern Class: close sum
-- statement:
--   The Etale Chern Class construction uses the close sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EtaleChernClassEqKummerClass.lean#L40-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EtaleChernClassEqKummerClass.lean#L40-L46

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

theorem GlobalTheory.CompanionTheory.EtaleChernClass.close_sum {M : Type*} [AddCommGroup M] (tce tbe tbc kv kw ku kvw i : M)
    (h₁ : tce - tbe + tbc = kv + kw - kvw) (h₂ : kvw = ku + i) :
    (-1 : ℤ) ^ 1 • ((tce - kw) - (tbe - ku) + (tbc - kv)) = i := by sorry
