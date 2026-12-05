-- Prove2me | Theorems.hex_78.hex_1e.Thm_GlobalTheory_SWQ_FinAnnih_annihilator_mem_nhds
-- name    : GlobalTheory.SWQ.FinAnnih.annihilator_mem_nhds
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T10:44:26.835101+00:00
-- url     : https://prove2.me/theorems/781e19f6-3433-54ca-a0bb-1efa7287cff7
-- title:
--   Fin Annih: annihilator mem nhds
-- statement:
--   The Fin Annih construction uses the annihilator mem nhds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/FiniteAdeleVectorAnnihilatorsCompactOpenBasis.lean#L298-L307
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/FiniteAdeleVectorAnnihilatorsCompactOpenBasis.lean#L298-L307

import Mathlib
import Definitions.hex_9a.hex_98.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DecayZero
import Definitions.hex_0a.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalComponentsNontrivialAdelicCharacter
import Definitions.hex_2d.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsPosNatMemOpenAdeleSubgroup
import Definitions.hex_c4.hex_19.Def_Formalism_LocalToGlobal_Columns_RecLevelTop
import Definitions.hex_68.hex_e8.Def_GroundTheory_GlobalFields_TateThesis_NoSmallSubgroups
import Definitions.hex_a6.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FiniteAdeleVectorAnnihilatorsCompactOpenBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx GlobalTheory.SWQ
open scoped TensorProduct NNReal ENNReal
noncomputable section
open GlobalTheory GlobalTheory.SWQ GlobalTheory.SWQ.FinAnnih
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.SWQ.FinAnnih.annihilator_mem_nhds {N : ℕ} (ψ : AddChar (AF F) ℂ) (hψ : Continuous ψ) (a : Fin N → F)
    (K : Set (Fin N → Af F)) (hK : IsCompact K) :
    {y : Fin N → Af F | ∀ u ∈ K, ψ (pairA F 0 (Bd (Af F) a u y)) = 1} ∈ 𝓝 0 := by sorry
