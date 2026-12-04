-- Prove2me | Theorems.hex_91.hex_e0.Thm_Formalism_L2_Fam_ThC_weilTiedEqOf
-- name    : Formalism.L2.Fam.ThC.weilTiedEqOf
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T08:30:08.484405+00:00
-- url     : https://prove2.me/theorems/91e00ce0-8e4a-57a1-9c7d-80354a70c2c7
-- title:
--   Th C: weil Tied Eq Of
-- statement:
--   The Th C construction uses the weil Tied Eq Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NumberFieldFamilies/ThetaC.lean#L255-L264
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NumberFieldFamilies/ThetaC.lean#L255-L264

import Definitions.hex_7e.hex_71.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCP
import Definitions.hex_5d.hex_33.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedWeilEq
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_9f.hex_10.Def_Formalism_LocalToGlobal_BesselHermitianTheta_BesselUnipotentSubgroup
import Definitions.hex_63.hex_eb.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ContDiff
open Formalism Formalism.L2 Formalism.L2.Fam Formalism.L2.Fam.ThC
open Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.MainNotions.Inhab
variable {D : D7}
attribute [instance] Free.fjAdd Free.fjMod
variable {ψ : AddChar (AF D.host.F) ℂ}
variable (G : FormGaps D) (P : PerGaps ψ) (hE : ExpU D) (Om : WeilC ψ) (c : ChrIn D) (f : Free Om)

theorem Formalism.L2.Fam.ThC.weilTiedEqOf (hS : SpSig D) (hW : WittLow D) (hψ : IsStdChar D ψ (-1)) :
    WeilCompatibleEquivariance (weilCompatibilityOf G P hE Om c f hS hW hψ) := by sorry
