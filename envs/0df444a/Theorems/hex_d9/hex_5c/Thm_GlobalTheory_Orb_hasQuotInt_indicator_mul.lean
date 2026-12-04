-- Prove2me | Theorems.hex_d9.hex_5c.Thm_GlobalTheory_Orb_hasQuotInt_indicator_mul
-- name    : GlobalTheory.Orb.hasQuotInt_indicator_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T11:13:18.675895+00:00
-- url     : https://prove2.me/theorems/d95c76ad-f400-579e-bccd-784b142c692f
-- title:
--   Orb: has Quot Int indicator mul
-- statement:
--   The Orb construction uses the has Quot Int indicator mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HasOrbIntTensorOfHasOrbInt.lean#L44-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HasOrbIntTensorOfHasOrbInt.lean#L44-L65

import Mathlib
import Definitions.hex_ab.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAuxiliaryPlaceNotMemFinset
import Definitions.hex_92.hex_76.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasOrbIntTensorOfHasOrbInt
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter GlobalTheory.AutomorphicL2Unitary GlobalTheory.RestrMeas
open scoped ENNReal NNReal Topology Pointwise
noncomputable section
open GlobalTheory GlobalTheory.Orb
variable {H : Type} [Group H] [MeasurableSpace H] [TopologicalSpace H] [IsTopologicalGroup H]
  [SecondCountableTopology H] [BorelSpace H] [LocallyCompactSpace H] [T2Space H] {T : Subgroup H} {dt : Measure T}
  {dh : Measure H} (hT : IsClosed (T : Set H)) [dt.IsHaarMeasure] [dt.IsMulRightInvariant] [SFinite dh]
  [dh.IsMulLeftInvariant]
include hT

theorem GlobalTheory.Orb.hasQuotInt_indicator_mul [IsFiniteMeasureOnCompacts dh] {K : Subgroup H} (ho : IsOpen (K : Set H))
    (hc : IsCompact (K : Set H)) :
    HasQuotInt T dt dh (((T : Set H) * (K : Set H)).indicator 1) (dh.real K / dt.real (K.subgroupOf T)) := by sorry
