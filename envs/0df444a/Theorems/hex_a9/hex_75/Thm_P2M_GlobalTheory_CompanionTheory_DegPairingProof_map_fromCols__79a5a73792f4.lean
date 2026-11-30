-- Prove2me | Theorems.hex_a9.hex_75.Thm_P2M_GlobalTheory_CompanionTheory_DegPairingProof_map_fromCols__79a5a73792f4
-- name    : P2M_GlobalTheory_CompanionTheory_DegPairingProof_map_fromCols__79a5a73792f4
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T16:49:48.093165+00:00
-- url     : https://prove2.me/theorems/a9757976-6dd3-53f6-bd5a-813720eda40e
-- title:
--   P2 M Global Theory Companion Theory Deg Pairing Proof map from Cols  79a5a73792f4: P2 M Global Theory Companion Theory Deg Pairing Proof map from Cols  79a5a73792f4
-- statement:
--   The P2 M Global Theory Companion Theory Deg Pairing Proof map from Cols  79a5a73792f4 construction uses the P2 M Global Theory Companion Theory Deg Pairing Proof map from Cols  79a5a73792f4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DegreePairingIdentity.lean#L244-L247
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DegreePairingIdentity.lean#L244-L247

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

theorem P2M_GlobalTheory_CompanionTheory_DegPairingProof_map_fromCols__79a5a73792f4 {R S ι κ₀ κ₁ : Type} (f : R → S) (B : Matrix ι κ₀ R) (A : Matrix ι κ₁ R) :
    (fromCols B A).map f = fromCols (B.map f) (A.map f) := by sorry

alias «GlobalTheory».«CompanionTheory».«DegPairingProof».«map_fromCols'» := P2M_GlobalTheory_CompanionTheory_DegPairingProof_map_fromCols__79a5a73792f4
