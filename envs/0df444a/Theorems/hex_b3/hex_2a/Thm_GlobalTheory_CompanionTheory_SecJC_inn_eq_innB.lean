-- Prove2me | Theorems.hex_b3.hex_2a.Thm_GlobalTheory_CompanionTheory_SecJC_inn_eq_innB
-- name    : GlobalTheory.CompanionTheory.SecJC.inn_eq_innB
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:18:35.166267+00:00
-- url     : https://prove2.me/theorems/b32ad92f-e61a-5e90-9be3-c23bb08ba57d
-- title:
--   Sec JC: inn eq inn B
-- statement:
--   The Sec JC construction uses the inn eq inn B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SecondIntegrandOfBound.lean#L85-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SecondIntegrandOfBound.lean#L85-L91

import Mathlib
import Definitions.hex_00.hex_c1.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_SmoothMajorants_Bounds
import Definitions.hex_71.hex_35.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsRightTranslate
import Definitions.hex_9a.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_VolumeSingularMatricesZero
import Definitions.hex_a4.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondIntegrandOfBound
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open Ad3.K Ad3.K.LC Ad3.K.LC.B
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SecJC

theorem GlobalTheory.CompanionTheory.SecJC.inn_eq_innB (Ψ : Sw) (g : GL (Fin 3) ℂ) (Φ : Sw)
    (hΦ : ∀ (X : M23) (q : Fin 2 → ℂ), Φ (X, q) =
      Ψ (Matrix.of.symm (Matrix.of X * (g : Matrix (Fin 3) (Fin 3) ℂ)), q))
    (h : M22) (t : ℂ) : inn Ψ g (Matrix.of h) t = innB Φ h t 1 1 := by sorry
