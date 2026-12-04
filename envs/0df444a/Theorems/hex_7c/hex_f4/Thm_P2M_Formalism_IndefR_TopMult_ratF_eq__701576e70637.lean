-- Prove2me | Theorems.hex_7c.hex_f4.Thm_P2M_Formalism_IndefR_TopMult_ratF_eq__701576e70637
-- name    : P2M_Formalism_IndefR_TopMult_ratF_eq__701576e70637
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T12:04:53.061428+00:00
-- url     : https://prove2.me/theorems/7cf4da2f-8a42-5043-9732-53cdcaac26bb
-- title:
--   P2 M Formalism Indef R Top Mult rat F eq  701576e70637: P2 M Formalism Indef R Top Mult rat F eq  701576e70637
-- statement:
--   The P2 M Formalism Indef R Top Mult rat F eq  701576e70637 construction uses the P2 M Formalism Indef R Top Mult rat F eq  701576e70637 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/TopMult.lean#L218-L219
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/TopMult.lean#L218-L219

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

theorem P2M_Formalism_IndefR_TopMult_ratF_eq__701576e70637 (γ : GQ V) : Bridge.ratF V γ = (finHom V).rangeRestrict (γ : GA D V) := by sorry

alias «Formalism».«IndefR».«TopMult».«ratF_eq'» := P2M_Formalism_IndefR_TopMult_ratF_eq__701576e70637
