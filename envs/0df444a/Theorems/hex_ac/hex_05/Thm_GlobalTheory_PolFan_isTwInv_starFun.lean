-- Prove2me | Theorems.hex_ac.hex_05.Thm_GlobalTheory_PolFan_isTwInv_starFun
-- name    : GlobalTheory.PolFan.isTwInv_starFun
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T10:13:39.526987+00:00
-- url     : https://prove2.me/theorems/ac055f9d-f840-5c3e-8a9e-2781f8f451ef
-- title:
--   Pol Fan: is Tw Inv star Fun
-- statement:
--   The Pol Fan construction uses the is Tw Inv star Fun property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/StarDepthToFunNonneg.lean#L118-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/StarDepthToFunNonneg.lean#L118-L121

import Mathlib
import Definitions.hex_9c.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsBaryStageStart
import Definitions.hex_30.hex_97.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsStrictIff
import Definitions.hex_b8.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StarDepthToFunNonneg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolCell
open GlobalTheory GlobalTheory.PolFan
variable {E : Type} [Field E] [NumberField E] [IsCMField E] (H : Host E)

theorem GlobalTheory.PolFan.isTwInv_starFun {ψ w : InvFun (𝓞 E)} (hψ : IsTwInv H ψ) (hd : IsTwInv H (starDepth H.bar ψ w)) (K D : ℕ) :
    IsTwInv H (starFun H.bar ψ w K D) := by sorry
