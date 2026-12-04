-- Prove2me | Theorems.hex_aa.hex_1f.Thm_Formalism_IndefR_Fock_IoExist_polySubst_diag_minorMinus
-- name    : Formalism.IndefR.Fock.IoExist.polySubst_diag_minorMinus
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T21:56:42.999147+00:00
-- url     : https://prove2.me/theorems/aa1f12f2-7afe-5801-9307-9909aefce672
-- title:
--   Io Exist: poly Subst diag minor Minus
-- statement:
--   The Io Exist construction uses the poly Subst diag minor Minus property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/IoExist.lean#L534-L566
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/IoExist.lean#L534-L566

import Definitions.hex_bc.hex_e2.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_RealKVCompatU
import Definitions.hex_1f.hex_45.Def_Formalism_LocalToGlobal_IndefiniteReal_FockModel2
import Definitions.hex_89.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ContinuousSplitInv
import Definitions.hex_3f.hex_c4.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_IoExist
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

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

theorem Formalism.IndefR.Fock.IoExist.polySubst_diag_minorMinus (p : D.what₂.Tau → ℕ) (t₁ : ∀ τ, Fin (p τ) → ℂ)
    (t₂ : ∀ τ, Fin (m - p τ) → ℂ) (t : D.what₂.Tau → Fin n → ℂ) (ht : ∀ τ c, t τ c ≠ 0) (τ : D.what₂.Tau) (k : ℕ)
    (hkn : k ≤ n) (hkm : p τ + k ≤ m) :
    polySubst p (fun τ => Matrix.diagonal (t₁ τ)) (fun τ => Matrix.diagonal (t₂ τ)) (fun τ => Matrix.diagonal (t τ))
        (minorMinus τ (p τ) k : MvPolynomial (FVar D m n) ℂ) =
      MvPolynomial.C ((∏ r ∈ Finset.range k, rowM t τ r) * ∏ β ∈ Finset.range k, colM p t₂ τ β) *
        minorMinus τ (p τ) k := by sorry
