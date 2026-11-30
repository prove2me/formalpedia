-- Prove2me | Theorems.hex_d4.hex_16.Thm_GlobalTheory_CompanionTheory_DegPairingProof_fr_fromCols
-- name    : GlobalTheory.CompanionTheory.DegPairingProof.fr_fromCols
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T21:55:28.569432+00:00
-- url     : https://prove2.me/theorems/d41645a5-fea7-5046-a1a9-edcef8114450
-- title:
--   Deg Pairing Proof: fr from Cols
-- statement:
--   The Deg Pairing Proof construction uses the fr from Cols property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DegreePairingIdentity.lean#L256-L259
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DegreePairingIdentity.lean#L256-L259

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

theorem GlobalTheory.CompanionTheory.DegPairingProof.fr_fromCols (x : GA E n) {κ₀ κ₁ : Type} (B : Matrix (Fin n) κ₀ E) (A : Matrix (Fin n) κ₁ E) :
    fr x (fromCols B A) = fromCols (fr x B) (fr x A) := by sorry
