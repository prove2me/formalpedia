-- Prove2me | Theorems.hex_7f.hex_51.Thm_Formalism_L2_Fam_ThC_fock_symp
-- name    : Formalism.L2.Fam.ThC.fock_symp
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T13:02:58.106482+00:00
-- url     : https://prove2.me/theorems/7f514977-7c4d-5539-8e06-e2f4902ea9a9
-- title:
--   Th C: fock symp
-- statement:
--   The Th C construction uses the fock symp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NumberFieldFamilies/ThetaCJ.lean#L291-L298
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NumberFieldFamilies/ThetaCJ.lean#L291-L298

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

theorem Formalism.L2.Fam.ThC.fock_symp (s : GA D V) (t : GA D W) {x : WA V W} (hx : IsRealW V W x) (y : WA V W) :
    sympl V W (fockJ s t x) (fockJ s t y) = sympl V W x y := by sorry
