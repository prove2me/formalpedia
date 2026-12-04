-- Prove2me | Theorems.hex_c5.hex_0e.Thm_Formalism_IndefR_Fock_IoExist_scal_id
-- name    : Formalism.IndefR.Fock.IoExist.scal_id
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T21:56:48.693489+00:00
-- url     : https://prove2.me/theorems/c50ed85d-73f2-506a-8fe9-9f22eccf1586
-- title:
--   Io Exist: scal id
-- statement:
--   The Io Exist construction uses the scal id property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/IoExist.lean#L649-L706
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/IoExist.lean#L649-L706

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

theorem Formalism.IndefR.Fock.IoExist.scal_id (p : D.what₂.Tau → ℕ) (a : ℤ) (e : D.what₂.Tau → ℤ) (t₁ : ∀ τ, Fin (p τ) → ℂ)
    (t₂ : ∀ τ, Fin (m - p τ) → ℂ) (t : D.what₂.Tau → Fin n → ℂ) (h1 : ∀ τ i, t₁ τ i ≠ 0)
    (h2 : ∀ τ j, ‖t₂ τ j‖ = 1) (h3 : ∀ τ c, t τ c ≠ 0) (ap am : D.what₂.Tau → ℕ → ℕ)
    (hap : ∀ τ, Antitone (ap τ)) (ham : ∀ τ, Antitone (am τ)) (hap0 : ∀ τ i, p τ ≤ i → ap τ i = 0)
    (ham0 : ∀ τ b, m - p τ ≤ b → am τ b = 0)
    (hcard : ∀ τ, ((Finset.range (p τ)).filter (fun i => ap τ i ≠ 0)).card +
      ((Finset.range (m - p τ)).filter (fun b => am τ b ≠ 0)).card ≤ n) (τ : D.what₂.Tau) :
    (∏ i, t₁ τ i) ^ (a - e τ) * (∏ j, t₂ τ j) ^ (-a - e τ) * (∏ c, t τ c) ^ (-dExp m p e τ) *
        ((∏ α ∈ Finset.range (p τ), (rowP t τ α * colP p t₁ τ α) ^ ap τ α) *
          ∏ r ∈ Finset.range (m - p τ), (rowM t τ r * colM p t₂ τ r) ^ am τ r) =
      (∏ i, t₁ τ i ^ ((ap τ i : ℤ) + a - e τ)) * (∏ j, t₂ τ j ^ (-(am τ j : ℤ) - a - e τ)) *
        ∏ c, t τ c ^ nuDelta n m p e ap am τ c := by sorry
