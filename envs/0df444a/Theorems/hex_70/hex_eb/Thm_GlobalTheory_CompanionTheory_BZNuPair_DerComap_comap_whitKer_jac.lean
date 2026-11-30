-- Prove2me | Theorems.hex_70.hex_eb.Thm_GlobalTheory_CompanionTheory_BZNuPair_DerComap_comap_whitKer_jac
-- name    : GlobalTheory.CompanionTheory.BZNuPair.DerComap.comap_whitKer_jac
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T07:28:33.250523+00:00
-- url     : https://prove2.me/theorems/70eb0d26-428f-57c4-8489-f59109ca10fa
-- title:
--   Der Comap: comap whit Ker jac
-- statement:
--   The Der Comap construction uses the comap whit Ker jac property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerKernelPullbackJacquet.lean#L288-L293
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerKernelPullbackJacquet.lean#L288-L293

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
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {N : ℕ} (d : Fin 2 → ℕ) (h : ∑ a, d a = N)
variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem GlobalTheory.CompanionTheory.BZNuPair.DerComap.comap_whitKer_jac (ψ : AddChar k Circle) (π : Representation ℂ (GL (Fin N) k) V) :
    (whitKer ψ d (jac (stdBlocks d h) π)).comap
        (Submodule.mkQ (twKer π (unipRad k (stdBlocks d h)) 1)) =
      twKer π (derUnip k N (d 0)) (derChar k ψ N (d 0)) := by sorry
