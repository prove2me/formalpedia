-- Prove2me | Theorems.hex_7c.hex_41.Thm_Formalism_L2_Fam_ThC_besC_add
-- name    : Formalism.L2.Fam.ThC.besC_add
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:13:16.028037+00:00
-- url     : https://prove2.me/theorems/7c41d784-f42a-52f6-8132-0702d4976b8d
-- title:
--   Th C: bes C add
-- statement:
--   The Th C construction uses the bes C add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NumberFieldFamilies/ThetaCP.lean#L268-L275
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NumberFieldFamilies/ThetaCP.lean#L268-L275

import Definitions.hex_ce.hex_ff.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCW
import Definitions.hex_7e.hex_71.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCP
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
open Formalism.MainNotions.Inhab Formalism.BasicNotions.Examples₂
variable {D : D7}
variable {ψ : AddChar (AF D.host.F) ℂ} {A B : HSp D} {ι : A.V →ₗ[D.host.E] B.V}

theorem Formalism.L2.Fam.ThC.besC_add (G : FormGaps D) (P : PerGaps ψ) (petF : HSp D → ℝ) (d : BesDat A B ι) (φ φ' : afC D A) (F : cuspC D B) :
    besC ψ petF d (φ + φ') F = besC ψ petF d φ F + besC ψ petF d φ' F := by sorry
