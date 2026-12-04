-- Prove2me | Theorems.hex_80.hex_54.Thm_GlobalTheory_CompanionTheory_DegPairingProof_deg_pair
-- name    : GlobalTheory.CompanionTheory.DegPairingProof.deg_pair
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:57:07.077669+00:00
-- url     : https://prove2.me/theorems/8054ae7b-7152-578c-88b8-8c1bad05ef9a
-- title:
--   Deg Pairing Proof: deg pair
-- statement:
--   The Deg Pairing Proof construction uses the deg pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DegreePairingIdentity.lean#L426-L518
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DegreePairingIdentity.lean#L426-L518

import Mathlib
import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Definitions.hex_58.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DegreePairingIdentity
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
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
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

theorem GlobalTheory.CompanionTheory.DegPairingProof.deg_pair (hWF : WedgeF) (hWI : WedgeI) (hMF : MulF) (hMI : MulI) (hPF : PairF) (hPI : PairI)
    (hSz : SzFin) (hFS : FinSupp) (hL : LogAbsBasic) (hC : ConjPlaces) (x : GA E n) (d : GL (Fin n) E)
    {a b : ℕ} (B : Matrix (Fin n) (Fin a) E) (A : Matrix (Fin n) (Fin b) E)
    (hli : LinearIndependent E (fromCols B A)ᵀ) (hlB : LinearIndependent E Bᵀ)
    (h1 : (B.map (conjE E))ᵀ * (d⁻¹).val * B = 0) (h2 : (B.map (conjE E))ᵀ * (d⁻¹).val * A = 0)
    (h3 : (A.map (conjE E))ᵀ * (d⁻¹).val * B = 0) (hc : ((A.map (conjE E))ᵀ * (d⁻¹).val * A).det ≠ 0) :
    2 * (degG x (fromCols B A) - degG x B) ≤
      b * (Fintype.card (InfinitePlace E) * Real.posLog ((n : ℝ) * n) +
        logSizeM (twConj (thetaA E n) x (ratGL E n d))⁻¹.val) := by sorry
