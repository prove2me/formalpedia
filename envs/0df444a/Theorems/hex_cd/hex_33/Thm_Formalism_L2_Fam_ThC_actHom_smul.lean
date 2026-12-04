-- Prove2me | Theorems.hex_cd.hex_33.Thm_Formalism_L2_Fam_ThC_actHom_smul
-- name    : Formalism.L2.Fam.ThC.actHom_smul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T13:02:54.217493+00:00
-- url     : https://prove2.me/theorems/cd33634e-25ca-51db-b8ae-6bc907ce43ca
-- title:
--   Th C: act Hom smul
-- statement:
--   The Th C construction uses the act Hom smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NumberFieldFamilies/ThetaCJ.lean#L156-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NumberFieldFamilies/ThetaCJ.lean#L156-L158

import Definitions.hex_50.hex_25.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCN
import Definitions.hex_16.hex_8a.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCJ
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
variable {D : D7}
variable {V W : HSp D}

theorem Formalism.L2.Fam.ThC.actHom_smul (g : GA D V) (h : GA D W) (c : AE D) (x : WA V W) : actHom V W g h (c • x) = c • actHom V W g h x := by sorry
