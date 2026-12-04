-- Prove2me | Theorems.hex_ab.hex_50.Thm_P2M_GlobalTheory_CompanionTheory_DegPairingProof_clause__e13eeb0186b3
-- name    : P2M_GlobalTheory_CompanionTheory_DegPairingProof_clause__e13eeb0186b3
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:07:44.36723+00:00
-- url     : https://prove2.me/theorems/ab50fcf2-0c67-533c-a01a-6b7caa019d01
-- title:
--   P2 M Global Theory Companion Theory Deg Pairing Proof clause  e13eeb0186b3: P2 M Global Theory Companion Theory Deg Pairing Proof clause  e13eeb0186b3
-- statement:
--   The P2 M Global Theory Companion Theory Deg Pairing Proof clause  e13eeb0186b3 construction uses the P2 M Global Theory Companion Theory Deg Pairing Proof clause  e13eeb0186b3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DegreePairingIdentity.lean#L591-L611
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DegreePairingIdentity.lean#L591-L611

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
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

theorem P2M_GlobalTheory_CompanionTheory_DegPairingProof_clause__e13eeb0186b3 (hMF : MulF) (hMI : MulI) (hSz : SzFin) (hL : LogAbsBasic) (hC : ConjPlaces) (hB : DegBasisG)
    (x : GA E n) (d : GL (Fin n) E) :
    |deg x (⊤ : Submodule E (Fin n → E))| ≤
      n * (cK E n + 1) * (1 + logSize (twConj (thetaA E n) x (ratGL E n d))) := by sorry

alias «GlobalTheory».«CompanionTheory».«DegPairingProof».«clause₂» := P2M_GlobalTheory_CompanionTheory_DegPairingProof_clause__e13eeb0186b3
