-- Prove2me | Theorems.hex_af.hex_39.Thm_GlobalTheory_FlagMeas_LeviCompact_exists_eq_mul_preimage
-- name    : GlobalTheory.FlagMeas.LeviCompact.exists_eq_mul_preimage
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T01:47:09.685694+00:00
-- url     : https://prove2.me/theorems/af39dfdf-f483-5f02-963c-7e9d965ae404
-- title:
--   Levi Compact: exists eq mul preimage
-- statement:
--   The Levi Compact construction uses the exists eq mul preimage property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/VolumeMaximalCompactInterIsotropicFlagLevi.lean#L49-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/VolumeMaximalCompactInterIsotropicFlagLevi.lean#L49-L84

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_45.hex_00.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RiemannianHaarGaugeExistsPosUnique
import Definitions.hex_d1.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RiemannianHaarGaugeVolumeUnitaryGroupEqStatement
import Definitions.hex_b4.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SmallBallAsymptoticsPiWeightedStatement
import Definitions.hex_83.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsOrthonormalFrameOfFlagStatement
import Definitions.hex_d8.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CompleteIsotropicFrameSignatureEigenvectorsStatement
import Definitions.hex_e2.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsBlockDiagUnitaryProductHomStatement
import Definitions.hex_b8.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemMaxCompactInterLeviIffFrameStatement
import Definitions.hex_23.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_VolumeMaximalCompactInterIsotropicFlagLevi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
open GlobalTheory GlobalTheory.FlagMeas GlobalTheory.FlagMeas.LeviCompact

theorem GlobalTheory.FlagMeas.LeviCompact.exists_eq_mul_preimage {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [T2Space H] [MeasurableSpace H] [BorelSpace H] (ν : Measure G) [ν.IsHaarMeasure]
    (Φ : G →* H) (hc : Continuous Φ) (hi : Function.Injective Φ) (μ : Measure H) (h0 : μ (Set.range Φ)ᶜ = 0)
    (hinv : ∀ s ∈ Set.range Φ, μ.map (fun g => s * g) = μ) {U : Set H} (hU : IsOpen U) (h1 : (1 : H) ∈ U)
    (hfin : μ U ≠ ⊤) : ∃ α : NNReal, ∀ A, μ A = α * ν (Φ ⁻¹' A) := by sorry
