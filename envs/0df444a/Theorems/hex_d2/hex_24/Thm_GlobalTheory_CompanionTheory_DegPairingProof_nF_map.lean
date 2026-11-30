-- Prove2me | Theorems.hex_d2.hex_24.Thm_GlobalTheory_CompanionTheory_DegPairingProof_nF_map
-- name    : GlobalTheory.CompanionTheory.DegPairingProof.nF_map
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T21:56:07.582179+00:00
-- url     : https://prove2.me/theorems/d224ab82-af74-506f-8df7-994b4b026da6
-- title:
--   Deg Pairing Proof: n F map
-- statement:
--   The Deg Pairing Proof construction uses the n F map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DegreePairingIdentity.lean#L77-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DegreePairingIdentity.lean#L77-L84

import Mathlib
import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Definitions.hex_58.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DegreePairingIdentity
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
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Tf.Loc PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DegPairingProof

theorem GlobalTheory.CompanionTheory.DegPairingProof.nF_map {K K' ι κ : Type} [NormedField K] [NormedField K'] [Fintype κ] [DecidableEq κ]
    (ψ : K' ≃+* K) (hψ : ∀ y, ‖ψ y‖ = ‖y‖) (A : Matrix ι κ K') :
    nF (A.map ψ) = nF A := by sorry
