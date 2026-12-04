-- Prove2me | Theorems.hex_d6.hex_e4.Thm_Formalism_IndefR_Fock_IoExist_polySubst_unip_minorMinus
-- name    : Formalism.IndefR.Fock.IoExist.polySubst_unip_minorMinus
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T21:56:32.162195+00:00
-- url     : https://prove2.me/theorems/d6e4e8cd-4d6e-5db8-9a09-1da770bfac7c
-- title:
--   Io Exist: poly Subst unip minor Minus
-- statement:
--   The Io Exist construction uses the poly Subst unip minor Minus property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/IoExist.lean#L857-L907
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/IoExist.lean#L857-L907

import Definitions.hex_bc.hex_e2.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_RealKVCompatU
import Definitions.hex_1f.hex_45.Def_Formalism_LocalToGlobal_IndefiniteReal_FockModel2
import Definitions.hex_89.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ContinuousSplitInv
import Definitions.hex_3f.hex_c4.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_IoExist
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Mult Formalism.IndefR.Links
  Formalism.IndefR.WeilFull Formalism.IndefR.Fock.Exist Matrix
open scoped ComplexOrder
open Formalism Formalism.IndefR Formalism.IndefR.Fock Formalism.IndefR.Fock.IoExist
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {m n : ℕ}
open Formalism.IndefR.FockModel₂

theorem Formalism.IndefR.Fock.IoExist.polySubst_unip_minorMinus (p : D.what₂.Tau → ℕ) (u₁ : complexSquareMatrixFamily D p) (u₂ : complementBlockMatrixFamily D m p)
    (u : HFam D n) (hu₂ : ∀ τ, IsUpperUni (u₂ τ)) (hu : ∀ τ, IsLowerUni (u τ)) (τ : D.what₂.Tau) (k : ℕ)
    (hkn : k ≤ n) (hkm : p τ + k ≤ m) :
    polySubst p u₁ u₂ u (minorMinus τ (p τ) k : MvPolynomial (FVar D m n) ℂ) = minorMinus τ (p τ) k := by sorry
