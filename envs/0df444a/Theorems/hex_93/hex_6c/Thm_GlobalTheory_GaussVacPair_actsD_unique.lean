-- Prove2me | Theorems.hex_93.hex_6c.Thm_GlobalTheory_GaussVacPair_actsD_unique
-- name    : GlobalTheory.GaussVacPair.actsD_unique
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:23:49.174005+00:00
-- url     : https://prove2.me/theorems/936c14fd-c6b7-57ef-a754-d6121d1c8934
-- title:
--   Gauss Vac Pair: acts D unique
-- statement:
--   The Gauss Vac Pair construction uses the acts D unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGaussVacuumNondegenerateGaussianDualPair.lean#L17-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGaussVacuumNondegenerateGaussianDualPair.lean#L17-L31

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_69.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsComplexStructureGaussVacuumFockEquations
import Definitions.hex_ea.hex_68.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFiniteWeightComplementaryArchimedeanSchwar
import Definitions.hex_6f.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPositiveComplexStructureDarbouxPairStatement
import Definitions.hex_b4.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSiegelFockFormOfComplexStructureStatement
import Definitions.hex_a9.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSchwartzCexpNegFormStatement
import Definitions.hex_64.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGaussVacuumNondegenerateGaussianDualPair
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.GaussVacPair
open GlobalTheory.GaussFockJ GlobalTheory.ThK.EvAt0.PolD

theorem GlobalTheory.GaussVacPair.actsD_unique {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
    {T : ℝ → ((κ → AF F) → ℂ) → (κ → AF F) → ℂ} {f f₁ f₂ : SInf F κ}
    (h1 : ActsD (evI F) T f f₁) (h2 : ActsD (evI F) T f f₂) : f₁ = f₂ := by sorry
