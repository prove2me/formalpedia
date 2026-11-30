-- Prove2me | Theorems.hex_53.hex_dc.Thm_GlobalTheory_CompanionTheory_TorusCh_HeightBound_aeval_detPoly_smul
-- name    : GlobalTheory.CompanionTheory.TorusCh.HeightBound.aeval_detPoly_smul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T22:26:35.68267+00:00
-- url     : https://prove2.me/theorems/53dc75e8-8aa4-5d12-8b80-cd50a5c9c171
-- title:
--   Height Bound: aeval det Poly smul
-- statement:
--   The Height Bound construction uses the aeval det Poly smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsEpsilonCentralizerBound.lean#L89-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsEpsilonCentralizerBound.lean#L89-L95

import Mathlib
import Definitions.hex_46.hex_68.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MulEqOfRangeLe
import Definitions.hex_24.hex_86.Def_GroundTheory_AutomorphicForms_AnisotropicHeight
import Definitions.hex_ad.hex_42.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsFactor
import Definitions.hex_34.hex_db.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsEpsilonCentralizerBound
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

theorem GlobalTheory.CompanionTheory.TorusCh.HeightBound.aeval_detPoly_smul (h : Fin n → K[X]) (γ : Matrix (Fin n) (Fin n) K)
    (M : Matrix (Fin n) (Fin r) K) (N : Matrix (Fin r) (Fin n) K) (t : R) (y : Fin n → R) :
    MvPolynomial.aeval (t • y) (detPoly h γ M N) = t ^ r * MvPolynomial.aeval y (detPoly h γ M N) := by sorry
