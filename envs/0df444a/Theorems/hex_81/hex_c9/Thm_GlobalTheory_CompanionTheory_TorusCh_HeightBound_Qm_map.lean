-- Prove2me | Theorems.hex_81.hex_c9.Thm_GlobalTheory_CompanionTheory_TorusCh_HeightBound_Qm_map
-- name    : GlobalTheory.CompanionTheory.TorusCh.HeightBound.Qm_map
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T18:26:35.863575+00:00
-- url     : https://prove2.me/theorems/81c99e8d-be72-55ab-83ed-41ad3bd16142
-- title:
--   Height Bound: Qm map
-- statement:
--   The Height Bound construction uses the Qm map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsEpsilonCentralizerBound.lean#L61-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsEpsilonCentralizerBound.lean#L61-L71

import Mathlib
import Definitions.hex_46.hex_68.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MulEqOfRangeLe
import Definitions.hex_24.hex_86.Def_GroundTheory_AutomorphicForms_AnisotropicHeight
import Definitions.hex_ad.hex_42.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsFactor
import Definitions.hex_34.hex_db.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsEpsilonCentralizerBound
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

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
variable {R : Type*} [CommRing R] [Algebra K R] {R' : Type*} [CommRing R'] [Algebra K R']

theorem GlobalTheory.CompanionTheory.TorusCh.HeightBound.Qm_map (h : Fin n → K[X]) (γ : Matrix (Fin n) (Fin n) K) (M : Matrix (Fin n) (Fin r) K)
    (N : Matrix (Fin r) (Fin n) K) (f : R →ₐ[K] R') (z : Fin n → R) :
    (Qm h γ M N z).map f = Qm h γ M N (f ∘ z) := by sorry
