-- Prove2me | Theorems.hex_85.hex_40.Thm_Formalism_IndefR_Bridge_ClassPres_mulVec_eq
-- name    : Formalism.IndefR.Bridge.ClassPres.mulVec_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T09:05:00.313593+00:00
-- url     : https://prove2.me/theorems/85400c3c-bf5f-5b1a-9bd9-40d77636a8c6
-- title:
--   Class Pres: mul Vec eq
-- statement:
--   The Class Pres construction uses the mul Vec eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/BridgeLemmas.lean#L163-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/BridgeLemmas.lean#L163-L170

import Definitions.hex_a3.hex_05.Def_Formalism_LocalToGlobal_IndefiniteReal_Bridge
import Definitions.hex_a8.hex_9c.Def_Formalism_LocalToGlobal_IndefiniteReal_BridgeLemmas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.Bridge
open Formalism.L2.DIV
open Formalism.IndefR.Bridge.ClassPres
variable {G Γ : Type} [Group G] [Group Γ] {ι : Γ →* G}
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
variable {K : Type} [Field K] [NumberField K] [StarRing K]
variable {S : CSD K} {σ : K →+* ℂ} {ρ : Γ →* Module.End ℂ W} {J : Subgroup G} {χ : J →* ℂˣ}
  (P : ClassPres ι S σ ρ J χ)

theorem Formalism.IndefR.Bridge.ClassPres.mulVec_eq (a : Fin S.dim → ℂ) (j : Fin S.dim) :
    ((S.H.map σ).mulVec a) j = ∑ c, ((S.wt c : ℂ))⁻¹ * inner ℂ (P.coef ((S.basis j : S.Cl → S.V) c))
      (∑ i, a i • P.coef ((S.basis i : S.Cl → S.V) c)) := by sorry
