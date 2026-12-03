-- Prove2me | Theorems.hex_77.hex_c3.Thm_GlobalTheory_SplitOnto_gram_det_ne
-- name    : GlobalTheory.SplitOnto.gram_det_ne
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T08:01:37.135533+00:00
-- url     : https://prove2.me/theorems/77c3484e-b8e7-5fc1-a40f-45df8c9b0b16
-- title:
--   Split Onto: gram det ne
-- statement:
--   The Split Onto construction uses the gram det ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsSplitSupportedUnitaryComponent.lean#L92-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsSplitSupportedUnitaryComponent.lean#L92-L108

import Mathlib
import Definitions.hex_ae.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIntOv
import Definitions.hex_62.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsSplitSupportedUnitaryComponent
import Theorems.hex_c8.hex_44.Thm_Formalism_L2_Theta_gram_det_ne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.NTheta Formalism.IndefR.Datum IsDedekindDomain NumberField Matrix GlobalTheory.SplitHecke
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SplitOnto
variable {D : D7}

theorem GlobalTheory.SplitOnto.gram_det_ne (V : HSp D) : V.gram.det ≠ 0 := by sorry
