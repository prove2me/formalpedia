-- Prove2me | Theorems.hex_4d.hex_9c.Thm_GlobalTheory_MinorShiftJet_ordGE_zero_left
-- name    : GlobalTheory.MinorShiftJet.ordGE_zero_left
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T19:33:48.215577+00:00
-- url     : https://prove2.me/theorems/4d9c7c83-d735-4b81-a71e-23e08cd251fd
-- title:
--   Minor Shift Jet: ord GE zero left
-- statement:
--   The Minor Shift Jet construction uses the ord GE zero left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/ConstantCoeffSubstSame.lean#L18-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/ConstantCoeffSubstSame.lean#L18-L18

import Mathlib
import Definitions.hex_b8.hex_e5.Def_Formalism_LocalToGlobal_CharacterGerms_ContentLargeFromSupplies
import Definitions.hex_9e.hex_92.Def_Formalism_LocalToGlobal_CharacterGerms_ContentZeroAt
import Definitions.hex_46.hex_01.Def_Formalism_LocalToGlobal_CharacterGerms_LatticeInclusionFormsInjective
import Definitions.hex_4f.hex_de.Def_Formalism_LocalToGlobal_CharacterGerms_CoeffIterateZero
import Definitions.hex_7e.hex_fb.Def_Formalism_LocalToGlobal_CharacterGerms_CartesianBoundOnCurves
import Definitions.hex_ef.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ConstantCoeffSubstSame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open MvPowerSeries Formalism.IncomingBounds Formalism.L2.FormalSeriesBounds
open GlobalTheory GlobalTheory.MinorShiftJet
variable {k : Type} [CommRing k]

theorem GlobalTheory.MinorShiftJet.ordGE_zero_left {σ : Type} (g : MvPowerSeries σ k) : OrdGE 0 g := by sorry
