-- Prove2me | Theorems.hex_98.hex_fc.Thm_GlobalTheory_CompanionTheory_TorusCh_HeightBound_exists_factor
-- name    : GlobalTheory.CompanionTheory.TorusCh.HeightBound.exists_factor
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T22:26:23.056075+00:00
-- url     : https://prove2.me/theorems/98fc9d60-0d5a-53c2-9c46-50c8c7c8f619
-- title:
--   Height Bound: exists factor
-- statement:
--   The Height Bound construction uses the exists factor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsEpsilonCentralizerBound.lean#L17-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsEpsilonCentralizerBound.lean#L17-L19

import Mathlib
import Definitions.hex_46.hex_68.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MulEqOfRangeLe
import Definitions.hex_24.hex_86.Def_GroundTheory_AutomorphicForms_AnisotropicHeight
import Definitions.hex_ad.hex_42.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsFactor
import Definitions.hex_34.hex_db.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsEpsilonCentralizerBound
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_02.hex_60.Thm_UpperTheory_Reformulated_B_ExistsFactor_exists_factor

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Polynomial GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Tf.Loc PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4 GlobalTheory.CompanionTheory.TorusCh
open scoped Pointwise
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TorusCh GlobalTheory.CompanionTheory.TorusCh.HeightBound
variable {K : Type} [Field K] {n r : ℕ}

theorem GlobalTheory.CompanionTheory.TorusCh.HeightBound.exists_factor (e : Matrix (Fin n) (Fin n) K) (he : e * e = e) :
    ∃ (r : ℕ) (M : Matrix (Fin n) (Fin r) K) (N : Matrix (Fin r) (Fin n) K), N * M = 1 ∧ M * N = e := by sorry
