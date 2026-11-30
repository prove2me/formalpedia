-- Prove2me | Theorems.hex_9a.hex_a2.Thm_GlobalTheory_CompanionTheory_SW_GBall_q_nonprim
-- name    : GlobalTheory.CompanionTheory.SW.GBall.q_nonprim
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T16:28:06.696097+00:00
-- url     : https://prove2.me/theorems/9aa22328-f433-57ba-b4e2-5344be6880a3
-- title:
--   GBall: q nonprim
-- statement:
--   The GBall construction uses the q nonprim property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/LocalQuadraticDensityBoundNonzero.lean#L225-L238
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/LocalQuadraticDensityBoundNonzero.lean#L225-L238

import Mathlib
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_16.hex_2f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LocalQuadraticDensityNearOneStatement
import Definitions.hex_d5.hex_a4.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_StandardLocalHaarPropertiesStatement
import Definitions.hex_06.hex_03.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CompletionIsLocalRingStatement
import Definitions.hex_75.hex_2b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LocalQuadraticDensityBoundNonzero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.GBall
variable {F : Type} [Field F] [NumberField F]
variable {v : HeightOneSpectrum (𝓞 F)} {ι : Type} [Fintype ι]

theorem GlobalTheory.CompanionTheory.SW.GBall.q_nonprim (h2 : Valued.v (2 : Fv F v) = 1) {B : Matrix ι ι (Fv F v)}
    (hB : ∀ i j, B i j ∈ v.adicCompletionIntegers F) {π : Fv F v}
    (hπ : Valued.v π = WithZero.exp (-1 : ℤ)) {x : ι → Fv F v}
    (hx : ∀ i, x i ∈ v.adicCompletionIntegers F) (hnp : ¬ ∃ i, Valued.v (x i) = 1) :
    Valued.v ((2 : Fv F v)⁻¹ * (x ⬝ᵥ (B *ᵥ x))) ≤ WithZero.exp (-2 : ℤ) := by sorry
