-- Prove2me | Theorems.hex_89.hex_02.Thm_GlobalTheory_CompanionTheory_RedCov_Levi_iM_map
-- name    : GlobalTheory.CompanionTheory.RedCov.Levi.iM_map
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:30:39.996482+00:00
-- url     : https://prove2.me/theorems/8902721d-b595-5e00-9e5d-8f406210853c
-- title:
--   Levi: i M map
-- statement:
--   The Levi construction uses the i M map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WittFrameReduceRank.lean#L478-L483
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WittFrameReduceRank.lean#L478-L483

import Mathlib
import Definitions.hex_56.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RatVInjective
import Definitions.hex_21.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WittFrameReduceRank
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Matrix
open Formalism.UG (cT cT_mul cT_one UJ bc)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RedCov GlobalTheory.CompanionTheory.RedCov.Levi
open NumberField GlobalTheory.SiegelSet Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU PositivityTheory.ThKR GlobalTheory.CompanionTheory.RedCov
open scoped TensorProduct

theorem GlobalTheory.CompanionTheory.RedCov.Levi.iM_map {R R' : Type} [CommRing R] [CommRing R'] {n m : ℕ} (φ : R →+* R') (P : Matrix (Fin n) (Fin m) R)
    (Q : Matrix (Fin m) (Fin n) R) (g : Matrix (Fin m) (Fin m) R) :
    (iM P Q g).map φ = iM (P.map φ) (Q.map φ) (g.map φ) := by sorry
