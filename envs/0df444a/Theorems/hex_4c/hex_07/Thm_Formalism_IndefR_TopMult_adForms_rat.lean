-- Prove2me | Theorems.hex_4c.hex_07.Thm_Formalism_IndefR_TopMult_adForms_rat
-- name    : Formalism.IndefR.TopMult.adForms_rat
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:15:05.465101+00:00
-- url     : https://prove2.me/theorems/4c076750-f4d6-544c-b67f-2da381246d22
-- title:
--   Top Mult: ad Forms rat
-- statement:
--   The Top Mult construction uses the ad Forms rat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/TopMult.lean#L223-L226
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/TopMult.lean#L223-L226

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

theorem Formalism.IndefR.TopMult.adForms_rat (hF : F ∈ Bridge.AdForms (Bridge.ratF V) c.coef.ρ J' χ')
    (γ : GA D V) (hγ : γ ∈ GQ V) (h : Bridge.Gf V) : F ((finHom V).rangeRestrict γ * h) = c.ρ γ (F h) := by sorry
