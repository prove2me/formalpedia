-- Prove2me | Theorems.hex_ae.hex_11.Thm_GlobalTheory_AlgInfChar_isPreconnected_invSet
-- name    : GlobalTheory.AlgInfChar.isPreconnected_invSet
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T06:05:50.169832+00:00
-- url     : https://prove2.me/theorems/ae111da2-abde-53c9-a0e9-683ea24fbcc3
-- title:
--   Alg Inf Char: is Preconnected inv Set
-- statement:
--   The Alg Inf Char construction uses the is Preconnected inv Set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DualInfinitesimalCharacterRegular.lean#L168-L197
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DualInfinitesimalCharacterRegular.lean#L168-L197

import Mathlib
import Definitions.hex_b4.hex_8e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__WignerVanishingGL_a065ac49061e0780
import Definitions.hex_6c.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DualInfinitesimalCharacterRegular
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix Topology GlobalTheory.CuspRep GlobalTheory.GKCoh GlobalTheory.WignerGL
open GlobalTheory GlobalTheory.AlgInfChar
variable {E : Type} [Field E] [NumberField E] {a : ℕ}
open scoped Matrix.Norms.Operator

theorem GlobalTheory.AlgInfChar.isPreconnected_invSet : IsPreconnected (invSet E a) := by sorry
