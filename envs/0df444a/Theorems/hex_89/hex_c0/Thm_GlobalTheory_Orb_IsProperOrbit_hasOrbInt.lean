-- Prove2me | Theorems.hex_89.hex_c0.Thm_GlobalTheory_Orb_IsProperOrbit_hasOrbInt
-- name    : GlobalTheory.Orb.IsProperOrbit.hasOrbInt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T02:26:58.812813+00:00
-- url     : https://prove2.me/theorems/89c096a2-f8fc-53ba-bfcd-ec0e81672e57
-- title:
--   Is Proper Orbit: has Orb Int
-- statement:
--   The Is Proper Orbit construction uses the has Orb Int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/MeasurePreservingRmulQuotMeas.lean#L417-L421
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/MeasurePreservingRmulQuotMeas.lean#L417-L421

import Mathlib
import Definitions.hex_f4.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AestronglyMeasurableQuotMeasureIffLift
import Definitions.hex_8b.hex_30.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsBruhatFunctionOfClosedEmbedding
import Definitions.hex_dc.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsIsQuotientMeasureOfBruhatFunction
import Definitions.hex_66.hex_52.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MeasurePreservingRmulQuotMeas
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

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
variable [LocallyCompactSpace H] [SecondCountableTopology H] [BorelSpace H] [dh.IsHaarMeasure] [dt.IsHaarMeasure]
  [dt.IsMulRightInvariant]

theorem GlobalTheory.Orb.IsProperOrbit.hasOrbInt (h : IsProperOrbit (cent γ) γ) (hf : Continuous f) (hc : HasCompactSupport f) :
    HasOrbInt dh γ dt f (orbInt dh γ dt f) := by sorry
