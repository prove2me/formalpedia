-- Prove2me | Theorems.hex_94.hex_3c.Thm_GlobalTheory_Mass_Model_finiteClasses_record
-- name    : GlobalTheory.Mass.Model.finiteClasses_record
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T07:50:55.912251+00:00
-- url     : https://prove2.me/theorems/943c7412-f143-593e-9c37-d34e80b390f3
-- title:
--   Model: finite Classes record
-- statement:
--   The Model construction uses the finite Classes record property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ClassMassBotBotOfInfinite.lean#L274-L287
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ClassMassBotBotOfInfinite.lean#L274-L287

import Mathlib
import Definitions.hex_a4.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ClassMassEqSumOfBijective
import Definitions.hex_c2.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ClassMassBotBotOfInfinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.UG
open GlobalTheory GlobalTheory.Mass GlobalTheory.Mass.Model
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.Mass.Model.finiteClasses_record {D : D7} (V : HSp D) (hσ : IsCMExt D.host.F D.host.E D.sp.cm.sig)
    (hJ : IsHermND D.sp.cm.sig V.gram) (hd : IsTotDef D.sp.cm.sig V.gram) {K : Subgroup (GA D V)}
    (hc : IsCompact (K : Set (GA D V))) (ho : IsOpen ((K ⊔ GinfC V : Subgroup (GA D V)) : Set (GA D V))) :
    FiniteClasses (GQ V) (K ⊔ GinfC V) := by sorry
