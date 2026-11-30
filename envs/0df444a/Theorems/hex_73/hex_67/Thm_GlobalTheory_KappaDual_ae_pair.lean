-- Prove2me | Theorems.hex_73.hex_67.Thm_GlobalTheory_KappaDual_ae_pair
-- name    : GlobalTheory.KappaDual.ae_pair
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T00:16:19.594375+00:00
-- url     : https://prove2.me/theorems/7367560a-f1a4-5c3d-b4af-55404bc8d005
-- title:
--   Kappa Dual: ae pair
-- statement:
--   The Kappa Dual construction uses the ae pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/TensorMomentEstimate.lean#L23-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/TensorMomentEstimate.lean#L23-L30

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_00.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DiscreteSeriesUnitarySmoothBasicStatement
import Definitions.hex_db.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FrepDiscreteSeriesSumStatement
import Definitions.hex_65.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_TensorRawOfFrepStatement
import Definitions.hex_30.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsKTypeNonzeroBesselStatement
import Definitions.hex_6b.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselFunctionalSideGrowthStatement
import Definitions.hex_fc.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselSumDecompositionStatement
import Definitions.hex_c5.hex_53.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_TensorMomentEstimate
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.KappaDual

theorem GlobalTheory.KappaDual.ae_pair {k r : ℕ} {U V : Set (Mx k r)} {μ ν : Measure (Formalism.QuantumDeterminants.Mt k r)}
    (hμ : PI.BesselPeriodGGP.IsHaarOn U μ) (hν : PI.BesselPeriodGGP.IsHaarOn V ν) :
    ∀ᵐ p ∂(μ.prod ν), Matrix.of p.1 ∈ U ∧ Matrix.of p.2 ∈ V := by sorry
