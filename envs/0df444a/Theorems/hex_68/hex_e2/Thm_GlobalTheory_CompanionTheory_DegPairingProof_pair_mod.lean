-- Prove2me | Theorems.hex_68.hex_e2.Thm_GlobalTheory_CompanionTheory_DegPairingProof_pair_mod
-- name    : GlobalTheory.CompanionTheory.DegPairingProof.pair_mod
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T21:56:23.389265+00:00
-- url     : https://prove2.me/theorems/68e2d5cf-5c02-534d-b956-a665a1839a76
-- title:
--   Deg Pairing Proof: pair mod
-- statement:
--   The Deg Pairing Proof construction uses the pair mod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DegreePairingIdentity.lean#L13-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DegreePairingIdentity.lean#L13-L22

import Mathlib
import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Definitions.hex_58.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DegreePairingIdentity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Tf.Loc PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DegPairingProof

theorem GlobalTheory.CompanionTheory.DegPairingProof.pair_mod {K ι κ₀ κ₁ : Type} [CommRing K] [Fintype ι] [Fintype κ₀] [Fintype κ₁]
    (Vc V : Matrix ι κ₀ K) (Uc U : Matrix ι κ₁ K) (D : Matrix ι ι K) (Zc Z : Matrix κ₀ κ₁ K)
    (h1 : Vcᵀ * D * V = 0) (h2 : Vcᵀ * D * U = 0) (h3 : Ucᵀ * D * V = 0) :
    (Uc - Vc * Zc)ᵀ * (D * (U - V * Z)) = Ucᵀ * D * U := by sorry
