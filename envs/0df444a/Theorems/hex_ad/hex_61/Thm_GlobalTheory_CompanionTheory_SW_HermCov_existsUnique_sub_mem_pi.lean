-- Prove2me | Theorems.hex_ad.hex_61.Thm_GlobalTheory_CompanionTheory_SW_HermCov_existsUnique_sub_mem_pi
-- name    : GlobalTheory.CompanionTheory.SW.HermCov.existsUnique_sub_mem_pi
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T19:24:47.308962+00:00
-- url     : https://prove2.me/theorems/ad619b0c-70ee-5eb0-b8dd-c2e8be95c165
-- title:
--   Herm Cov: exists Unique sub mem pi
-- statement:
--   The Herm Cov construction uses the exists Unique sub mem pi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HermitianCovolumeFormula.lean#L104-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HermitianCovolumeFormula.lean#L104-L108

import Mathlib
import Definitions.hex_06.hex_b4.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhittakerCovolume_MeasProps
import Definitions.hex_3c.hex_8e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ExistsUnitScalingSelfdualHermMeasures
import Definitions.hex_e0.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_SelfDualTransport
import Definitions.hex_16.hex_12.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AdelicCharacterTrivialAlmostEverywhere
import Definitions.hex_13.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianCovolumeFormula
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_73.hex_27.Thm_GlobalTheory_Orb_IsGroupCoord_pi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory HeckeCharacterZeroLocus.SiegelWeilU
open GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.HermSd
open scoped TensorProduct ENNReal Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.HermCov
open GroundTheory.Global GroundTheory.Automorphic.GJMatrix GlobalTheory.CompanionTheory.Hypotheses₂.OneV.Fth PositivityTheory.SiegelWeilFormula.KWhit.MeasP
attribute [local instance 100000] GroundTheory.Global.measurableSpace_adeleRing
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.CompanionTheory.SW.HermCov.existsUnique_sub_mem_pi {ι : Type} (x : ι → AF F) :
    ∃! k : ι → F, (fun i => x i - algebraMap F (AF F) (k i)) ∈
      Set.univ.pi fun _ : ι => fundamentalSet F := by sorry
