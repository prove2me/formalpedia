-- Prove2me | Theorems.hex_51.hex_c8.Thm_GlobalTheory_CompanionTheory_PresRho_Verma_wt_lowPart
-- name    : GlobalTheory.CompanionTheory.PresRho.Verma.wt_lowPart
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T18:06:38.085237+00:00
-- url     : https://prove2.me/theorems/51c84617-a37e-5617-963c-036584a6d23f
-- title:
--   Verma: wt low Part
-- statement:
--   The Verma construction uses the wt low Part property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeightVectorMemLowSpanSupVerma.lean#L35-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeightVectorMemLowSpanSupVerma.lean#L35-L45

import Mathlib
import Definitions.hex_59.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ActEqZeroOfMem
import Definitions.hex_4e.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeightVectorMemLowSpanSupVerma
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
open GlobalTheory.CompanionTheory.PresRho.Verma

theorem GlobalTheory.CompanionTheory.PresRho.Verma.wt_lowPart {m : Fin n × Fin n →₀ ℕ} (hu : ¬ HasUpper m) : wt (lowPart m) = wt m := by sorry
