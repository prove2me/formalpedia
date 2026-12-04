-- Prove2me | Theorems.hex_9c.hex_58.Thm_Formalism_IndefR_Fock_IoExist_piAct_unip_delta
-- name    : Formalism.IndefR.Fock.IoExist.piAct_unip_delta
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T21:56:17.025241+00:00
-- url     : https://prove2.me/theorems/9c589141-b9de-59f5-8d5c-442144fcd951
-- title:
--   Io Exist: pi Act unip delta
-- statement:
--   The Io Exist construction uses the pi Act unip delta property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/IoExist.lean#L923-L963
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/IoExist.lean#L923-L963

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
open Formalism.IndefR.FockModel₂

theorem Formalism.IndefR.Fock.IoExist.piAct_unip_delta (p : D.what₂.Tau → ℕ) (hpm : ∀ τ, p τ ≤ m) (a : ℤ) (e : D.what₂.Tau → ℤ) (u₁ : complexSquareMatrixFamily D p)
    (u₂ : complementBlockMatrixFamily D m p) (u : HFam D n) (hu₁ : ∀ τ, IsUpperUni (u₁ τ)) (hu₂ : ∀ τ, IsUpperUni (u₂ τ))
    (hu : ∀ τ, IsLowerUni (u τ)) (ap am : D.what₂.Tau → ℕ → ℕ)
    (hap : ∀ τ, Antitone (ap τ)) (ham : ∀ τ, Antitone (am τ))
    (hcard : ∀ τ, ((Finset.range (p τ)).filter (fun i => ap τ i ≠ 0)).card +
      ((Finset.range (m - p τ)).filter (fun b => am τ b ≠ 0)).card ≤ n) :
    piAct p a e u₁ u₂ u (delta p (fun τ => m - p τ) ap am : MvPolynomial (FVar D m n) ℂ) =
      delta p (fun τ => m - p τ) ap am := by sorry
