-- Prove2me | Theorems.hex_d3.hex_4f.Thm_GlobalTheory_SchrodOsc_continuous_unitHom
-- name    : GlobalTheory.SchrodOsc.continuous_unitHom
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T11:02:22.655212+00:00
-- url     : https://prove2.me/theorems/d34f1022-612c-5261-9ea4-879452d2d20f
-- title:
--   Schrod Osc: continuous unit Hom
-- statement:
--   The Schrod Osc construction uses the continuous unit Hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsOscillatorActionNormalisingSchrodingerOper.lean#L136-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsOscillatorActionNormalisingSchrodingerOper.lean#L136-L148

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_7a.hex_e6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_RealMetaplecticRepresentation
import Definitions.hex_65.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryOsc
import Definitions.hex_9a.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOscillatorActionNormalisingSchrodingerOper
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open MeasureTheory Formalism.BasicNotions.TH GlobalTheory.RealLift GlobalTheory.RealWeil Matrix
noncomputable section
open GlobalTheory GlobalTheory.SchrodOsc
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P Q R S : ℕ} {G : Type} [Group G]

theorem GlobalTheory.SchrodOsc.continuous_unitHom [TopologicalSpace G] [IsTopologicalGroup G] (k : G →* (ι → Mat R S)) (hc : Continuous k)
    (hk : ∀ g w, (k g w)ᴴ * Jm R S * k g w = Jm R S) : Continuous (unitHom P Q k hk) := by sorry
