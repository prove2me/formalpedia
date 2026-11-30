-- Prove2me | Theorems.hex_52.hex_1e.Thm_GlobalTheory_CompanionTheory_DegPairingProof_fr_leftInv
-- name    : GlobalTheory.CompanionTheory.DegPairingProof.fr_leftInv
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T21:55:50.444009+00:00
-- url     : https://prove2.me/theorems/521e2736-3690-5f5e-83a8-b02d9b8f8265
-- title:
--   Deg Pairing Proof: fr left Inv
-- statement:
--   The Deg Pairing Proof construction uses the fr left Inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DegreePairingIdentity.lean#L261-L266
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DegreePairingIdentity.lean#L261-L266

import Mathlib
import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Definitions.hex_58.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DegreePairingIdentity
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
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

theorem GlobalTheory.CompanionTheory.DegPairingProof.fr_leftInv (x : GA E n) {κ : Type} [Fintype κ] [DecidableEq κ] (M : Matrix (Fin n) κ E)
    (L : Matrix κ (Fin n) E) (hLM : L * M = 1) :
    (L.map (algebraMap E (Ad E)) * x.val) * fr x M = 1 := by sorry
