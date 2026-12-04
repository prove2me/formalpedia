-- Prove2me | Theorems.hex_80.hex_3b.Thm_Formalism_IndefR_Bridge_ClassPres_comb_zero_of_mulVec
-- name    : Formalism.IndefR.Bridge.ClassPres.comb_zero_of_mulVec
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T09:59:51.523232+00:00
-- url     : https://prove2.me/theorems/803bd72f-0da7-5a06-9cee-017f118309d4
-- title:
--   Class Pres: comb zero of mul Vec
-- statement:
--   The Class Pres construction uses the comb zero of mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/BridgeLemmas.lean#L172-L182
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/BridgeLemmas.lean#L172-L182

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

theorem Formalism.IndefR.Bridge.ClassPres.comb_zero_of_mulVec (a : Fin S.dim → ℂ) (h : (S.H.map σ).mulVec a = 0) (c : S.Cl) :
    ∑ i, a i • P.coef ((S.basis i : S.Cl → S.V) c) = 0 := by sorry
