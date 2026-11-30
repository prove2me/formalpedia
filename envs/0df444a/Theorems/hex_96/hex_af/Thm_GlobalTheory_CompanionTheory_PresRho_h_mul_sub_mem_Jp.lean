-- Prove2me | Theorems.hex_96.hex_af.Thm_GlobalTheory_CompanionTheory_PresRho_h_mul_sub_mem_Jp
-- name    : GlobalTheory.CompanionTheory.PresRho.h_mul_sub_mem_Jp
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T18:06:40.650481+00:00
-- url     : https://prove2.me/theorems/96affe5d-3855-5590-8922-cfecb6e5d2b9
-- title:
--   Pres Rho: h mul sub mem Jp
-- statement:
--   The Pres Rho construction uses the h mul sub mem Jp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NatOfSimpleLoweringNilpotent.lean#L42-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NatOfSimpleLoweringNilpotent.lean#L42-L59

import Mathlib
import Definitions.hex_59.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ActEqZeroOfMem
import Definitions.hex_7c.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NatOfSimpleLoweringNilpotent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory.Automorphic.HarishChandra
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PresRho
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.PresRho.h_mul_sub_mem_Jp {μ : Fin n → ℤ} {x : U n} (hx : IsAdW μ x) {i j : Fin n}
    (hij : (j : ℕ) = i + 1) :
    (e (i, i) - e (j, j)) * x - ((1 : ℂ) + (μ i : ℂ) - (μ j : ℂ)) • x ∈ Jp n := by sorry
