-- Prove2me | Theorems.hex_c8.hex_e9.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_sub_oneE_mem_cone
-- name    : GlobalTheory.CompanionTheory.SurjectionOntoH4.sub_oneE_mem_cone
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:48:07.876523+00:00
-- url     : https://prove2.me/theorems/c8e94c64-5b03-576b-ac6b-8143d9ec9361
-- title:
--   Surjection Onto H4: sub one E mem cone
-- statement:
--   The Surjection Onto H4 construction uses the sub one E mem cone property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MonomialMemExceptionalIdeal.lean#L10-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MonomialMemExceptionalIdeal.lean#L10-L42

import Mathlib
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_56.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraMapConeRing
import Definitions.hex_83.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MonomialMemExceptionalIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SurjectionOntoH4
open CrystallineSemistableComparison.Onto

theorem GlobalTheory.CompanionTheory.SurjectionOntoH4.sub_oneE_mem_cone {n d : ℕ} {S : Finset (Fin d)} {g : Gam n d}
    (hg : g ∈ (cone S : AddSubmonoid (Gam n d))) (ht : 1 ≤ tdeg g) (k : Fin d)
    (hk : k ∈ S ∨ 1 ≤ g (Sum.inr k)) :
    g - oneE (Sum.inr k) ∈ (cone S : AddSubmonoid (Gam n d)) := by sorry
