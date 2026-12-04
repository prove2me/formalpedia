-- Prove2me | Theorems.hex_a9.hex_05.Thm_GlobalTheory_CompanionTheory_WeilSiegel_Free_Iso_exists_clear
-- name    : GlobalTheory.CompanionTheory.WeilSiegel.Free.Iso.exists_clear
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T15:53:33.618692+00:00
-- url     : https://prove2.me/theorems/a9059fbf-3522-5f08-845e-dcefc335324c
-- title:
--   Iso: exists clear
-- statement:
--   The Iso construction uses the exists clear property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SiegelWeilFreeOfCongruentForm.lean#L243-L255
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SiegelWeilFreeOfCongruentForm.lean#L243-L255

import Mathlib
import Definitions.hex_26.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HypOneZeroZero
import Definitions.hex_c4.hex_e3.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_SiegelWeilMeasureOfCongruentForm
import Definitions.hex_76.hex_32.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SiegelWeilFreeOfCongruentForm
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free GlobalTheory.CompanionTheory.SW.SWIsom
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeilSiegel GlobalTheory.CompanionTheory.WeilSiegel.Free GlobalTheory.CompanionTheory.WeilSiegel.Free.Iso
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]

theorem GlobalTheory.CompanionTheory.WeilSiegel.Free.Iso.exists_clear (v : HeightOneSpectrum (𝓞 F)) (s : Finset F) :
    ∃ c : F, c ≠ 0 ∧ ∀ x ∈ s, algebraMap F (Fv F v) (c * x) ∈ v.adicCompletionIntegers F := by sorry
