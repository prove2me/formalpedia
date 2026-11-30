-- Prove2me | Theorems.hex_af.hex_3d.Thm_GlobalTheory_Orb_isProperOrbit_of_isClosed
-- name    : GlobalTheory.Orb.isProperOrbit_of_isClosed
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T02:27:05.099619+00:00
-- url     : https://prove2.me/theorems/af3d3bdd-9b38-5f8b-a2eb-f2f6b816d47a
-- title:
--   Orb: is Proper Orbit of is Closed
-- statement:
--   The Orb construction uses the is Proper Orbit of is Closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/MeasurePreservingRmulQuotMeas.lean#L381-L412
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/MeasurePreservingRmulQuotMeas.lean#L381-L412

import Mathlib
import Definitions.hex_f4.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AestronglyMeasurableQuotMeasureIffLift
import Definitions.hex_8b.hex_30.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsBruhatFunctionOfClosedEmbedding
import Definitions.hex_dc.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsIsQuotientMeasureOfBruhatFunction
import Definitions.hex_66.hex_52.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MeasurePreservingRmulQuotMeas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set GlobalTheory.AutomorphicL2Unitary
open scoped ENNReal NNReal Topology Pointwise
noncomputable section
open GlobalTheory GlobalTheory.Orb
variable {H : Type} [Group H]
variable [MeasurableSpace H]
variable {dh : Measure H} {γ : H} {dt : Measure (cent γ)} {f f' : H → ℂ} {c c' : ℂ}
variable [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
omit [MeasurableSpace H]

theorem GlobalTheory.Orb.isProperOrbit_of_isClosed [LocallyCompactSpace H] [SecondCountableTopology H]
    (h : IsClosed (range fun x : H => x⁻¹ * γ * x)) : IsProperOrbit (cent γ) γ := by sorry
