-- Prove2me | Theorems.hex_5a.hex_86.Thm_GlobalTheory_CompanionTheory_BZNuPair_DerComap_mem_derUnip_of_col
-- name    : GlobalTheory.CompanionTheory.BZNuPair.DerComap.mem_derUnip_of_col
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T07:25:58.326069+00:00
-- url     : https://prove2.me/theorems/5a86431c-2d5b-5aea-a9ba-f18ba2898ba3
-- title:
--   Der Comap: mem der Unip of col
-- statement:
--   The Der Comap construction uses the mem der Unip of col property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerKernelPullbackJacquet.lean#L57-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerKernelPullbackJacquet.lean#L57-L65

import Mathlib
import Definitions.hex_85.hex_ed.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_UnipotentDerivatives_DerUnipLeUnipB
import Definitions.hex_1e.hex_27.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhitKerLeComapMap
import Definitions.hex_dc.hex_24.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_StdMaxParabolicRadicalLeBlockUnipotentRadical
import Definitions.hex_e2.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerKernelPullbackJacquet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.BZMir GlobalTheory.CompanionTheory.BZNuPair
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZNuPair GlobalTheory.CompanionTheory.BZNuPair.DerComap
variable {k : Type} [Field k] {N : ℕ} (d : Fin 2 → ℕ) (h : ∑ a, d a = N)

theorem GlobalTheory.CompanionTheory.BZNuPair.DerComap.mem_derUnip_of_col {n : ℕ} {g : GL (Fin N) k} (hg : g ∈ unipB k (Fin N))
    (hc : ∀ r i : Fin N, (i : ℕ) < n →
      (g : Matrix (Fin N) (Fin N) k) r i = (1 : Matrix (Fin N) (Fin N) k) r i) :
    g ∈ derUnip k N n := by sorry
