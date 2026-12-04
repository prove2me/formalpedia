-- Prove2me | Theorems.hex_bb.hex_9b.Thm_Formalism_IndefR_TopMult_adForms_of_lift
-- name    : Formalism.IndefR.TopMult.adForms_of_lift
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:15:09.708309+00:00
-- url     : https://prove2.me/theorems/bb9b7bdc-b672-5ff0-8e00-115df4c770cc
-- title:
--   Top Mult: ad Forms of lift
-- statement:
--   The Top Mult construction uses the ad Forms of lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/TopMult.lean#L413-L441
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/TopMult.lean#L413-L441

import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_93.hex_c7.Def_Formalism_LocalToGlobal_IndefiniteReal_IsMultMapUnivZero
import Definitions.hex_77.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_GinfCSecondCountable
import Definitions.hex_89.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ContinuousSplitInv
import Definitions.hex_64.hex_3e.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedDef
import Definitions.hex_23.hex_95.Def_Formalism_LocalToGlobal_IndefiniteReal_TopMult
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.IndefR.Mult Formalism.IndefR.Links Formalism.IndefR.Lev
open scoped TensorProduct InnerProductSpace
open Formalism Formalism.IndefR Formalism.IndefR.TopMult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar} (θ : Datum.InfFam D) (M : DSModel V S) (c : CoefA V)
  (pr : c.W →ₗ[ℂ] SmT M →ₗ[ℂ] ℂ)
variable {θ M c pr}
variable {J' : Subgroup (Bridge.Gf V)} {χ' : J' →* ℂˣ} {F : Bridge.Gf V → c.W}
set_option maxHeartbeats 4000000
open Classical

theorem Formalism.IndefR.TopMult.adForms_of_lift (hc : c.Is) (hperf : Function.Bijective pr) {J : Set (GA D V)} {χ : GA D V → ℂ}
    (hlev : ∀ κ ∈ GfC V, ∀ hk : (finHom V).rangeRestrict κ ∈ J', κ ∈ J ∧ χ κ = χ' ⟨_, hk⟩)
    {T : MMap M} (hT : IsMultMap θ M J χ T)
    (K : ∀ a ∈ GinfC V, ∀ x (w : c.W), pr w = evL T x → pr (c.ρ a⁻¹ w) = evL T (x * a))
    (lf : Bridge.Gf V → GA D V) (hlfG : ∀ y, lf y ∈ GfC V) (hlf : ∀ y, (finHom V).rangeRestrict (lf y) = y)
    (F : Bridge.Gf V → c.W) (hF : ∀ y, pr (F y) = evL T (lf y)) :
    F ∈ Bridge.AdForms (Bridge.ratF V) c.coef.ρ J' χ' := by sorry
