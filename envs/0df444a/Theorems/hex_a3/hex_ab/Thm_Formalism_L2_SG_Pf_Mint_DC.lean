-- Prove2me | Theorems.hex_a3.hex_ab.Thm_Formalism_L2_SG_Pf_Mint_DC
-- name    : Formalism.L2.SG.Pf.Mint_DC
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T18:36:09.177269+00:00
-- url     : https://prove2.me/theorems/a3ab3db4-a7dd-5f62-9403-c3c9fba2ad46
-- title:
--   Pf: Mint DC
-- statement:
--   The Pf construction uses the Mint DC property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SaturatedPf.lean#L926-L935
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SaturatedPf.lean#L926-L935

import Mathlib
import Definitions.hex_54.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_Saturated
import Definitions.hex_b0.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SaturatedPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.Saturated
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}
  {Λ : Submodule (𝓞 E) S.V}
variable {F : LFlag S r T} {F₁ F₂ : LFlag S r T'} {n m : S.V ≃ₗ[E] S.V}

theorem Formalism.L2.SG.Pf.Mint_DC (g : ℕ) (hn : n ∈ NLam Λ F) (hm : m ∈ NLam Λ F₁) (hf : ∀ a, frame F₂ a = n (m (frame F₁ a)))
    (hz : F₂.zt = n (m F₁.zt)) (hL : IsLift Λ F) (hL₁ : IsLift Λ F₁) :
    Mint Λ g F F₂ = Formalism.HermitianLatticesTheory.gmap n (Mint Λ g F F₁) := by sorry
