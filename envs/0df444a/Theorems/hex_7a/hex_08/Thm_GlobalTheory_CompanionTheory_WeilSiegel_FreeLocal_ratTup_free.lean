-- Prove2me | Theorems.hex_7a.hex_08.Thm_GlobalTheory_CompanionTheory_WeilSiegel_FreeLocal_ratTup_free
-- name    : GlobalTheory.CompanionTheory.WeilSiegel.FreeLocal.ratTup_free
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:26:45.404565+00:00
-- url     : https://prove2.me/theorems/7a08826c-3bd5-5a86-a4e8-d751769fa3f8
-- title:
--   Free Local: rat Tup free
-- statement:
--   The Free Local construction uses the rat Tup free property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GlobalVolumeRankOneProduct.lean#L70-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GlobalVolumeRankOneProduct.lean#L70-L80

import Mathlib
import Definitions.hex_26.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HypOneZeroZero
import Definitions.hex_b6.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LinearlyIndependentFramesOpen
import Definitions.hex_40.hex_55.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GramFibreMeasureFreeTupleNeZeroFinite
import Definitions.hex_35.hex_da.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFibreMeasuresArchimedeanGramMap
import Definitions.hex_a8.hex_43.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_LBSubm
import Definitions.hex_3b.hex_30.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorLocallyCompactRing
import Definitions.hex_94.hex_b0.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CoordinateHaarMeasure
import Definitions.hex_b0.hex_9a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CompletionIsLocalRing
import Definitions.hex_b9.hex_f5.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_InfiniteAdelesLocalRingTotallyReal
import Definitions.hex_80.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GlobalVolumeRankOneProduct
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
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeilSiegel GlobalTheory.CompanionTheory.WeilSiegel.FreeLocal
open Set
variable {F E : Type} [Field F] [Field E] [Algebra F E]

theorem GlobalTheory.CompanionTheory.WeilSiegel.FreeLocal.ratTup_free (R : Type) [CommRing R] [Algebra F R] {M : ℕ} (X : Fin 1 → Fin M → E)
    (hX : LinearIndependent E X) : LinearIndependent (R ⊗[F] E) (ratTup (F := F) R X) := by sorry
