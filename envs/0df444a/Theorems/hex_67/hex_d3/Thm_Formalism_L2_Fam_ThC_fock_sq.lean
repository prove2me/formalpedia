-- Prove2me | Theorems.hex_67.hex_d3.Thm_Formalism_L2_Fam_ThC_fock_sq
-- name    : Formalism.L2.Fam.ThC.fock_sq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T13:02:21.645536+00:00
-- url     : https://prove2.me/theorems/67d3a6af-ef5c-5093-b508-cbc78b6e40f3
-- title:
--   Th C: fock sq
-- statement:
--   The Th C construction uses the fock sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NumberFieldFamilies/ThetaCJ.lean#L281-L289
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NumberFieldFamilies/ThetaCJ.lean#L281-L289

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

theorem Formalism.L2.Fam.ThC.fock_sq {s : GA D V} {t : GA D W} (s2 : s * s = 1) (t2 : t * t = 1) {x : WA V W} (hx : IsRealW V W x) :
    fockJ s t (fockJ s t x) = -x := by sorry
