-- Prove2me | Theorems.hex_84.hex_70.Thm_GlobalTheory_CompanionTheory_IsotropicDegreeBound_img_nrm_inf
-- name    : GlobalTheory.CompanionTheory.IsotropicDegreeBound.img_nrm_inf
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T22:00:46.926392+00:00
-- url     : https://prove2.me/theorems/84708a7b-2d95-59d0-8905-5656f3f1f108
-- title:
--   Isotropic Degree Bound: img nrm inf
-- statement:
--   The Isotropic Degree Bound construction uses the img nrm inf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OnlyIsotropicSubspaces.lean#L64-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OnlyIsotropicSubspaces.lean#L64-L82

import Mathlib
import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Definitions.hex_ba.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OnlyIsotropicSubspaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1
open GlobalTheory.CuspRep PositivityTheory.Rg.Tf.Loc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IsotropicDegreeBound
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

theorem GlobalTheory.CompanionTheory.IsotropicDegreeBound.img_nrm_inf (d : GL (Fin n) E) (W : Submodule E (Fin n → E)) (hW : img (nrm d) W = W) :
    img (nrm d) (W ⊓ perpD (conjE E) d W) = W ⊓ perpD (conjE E) d W := by sorry
