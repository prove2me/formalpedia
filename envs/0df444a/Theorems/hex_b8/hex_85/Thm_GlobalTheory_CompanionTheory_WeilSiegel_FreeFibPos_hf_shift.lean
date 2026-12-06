-- Prove2me | Theorems.hex_b8.hex_85.Thm_GlobalTheory_CompanionTheory_WeilSiegel_FreeFibPos_hf_shift
-- name    : GlobalTheory.CompanionTheory.WeilSiegel.FreeFibPos.hf_shift
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:05:51.485529+00:00
-- url     : https://prove2.me/theorems/b8857b4f-efd1-5b49-a8d1-0a323778a8a0
-- title:
--   Free Fib Pos: hf shift
-- statement:
--   The Free Fib Pos construction uses the hf shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankOneFibreMeasureLocal.lean#L46-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankOneFibreMeasureLocal.lean#L46-L52

import Mathlib
import Definitions.hex_03.hex_df.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianFormPrimitiveVectorPairingStatement
import Definitions.hex_84.hex_08.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuotientMeasureByInvariantSubgroupStatement
import Definitions.hex_ee.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DisintegrationHaarBaseStatement
import Definitions.hex_26.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HypOneZeroZero
import Definitions.hex_b8.hex_9e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_HermitianMatricesLocallyCompactBorel
import Definitions.hex_db.hex_3b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_WittExtensionArtinianRingStatement
import Definitions.hex_b6.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LinearlyIndependentFramesOpen
import Definitions.hex_fe.hex_a5.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_UnitsOpenEmbeddingLocalTensorStatement
import Definitions.hex_0f.hex_29.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorLocallyCompactRingStatement
import Definitions.hex_08.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankOneFibreMeasureLocal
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeilSiegel GlobalTheory.CompanionTheory.WeilSiegel.FreeFibPos
variable {A : Type} [CommRing A] (s : A →+* A) {ι : Type} [Fintype ι] (J : Matrix ι ι A)

theorem GlobalTheory.CompanionTheory.WeilSiegel.FreeFibPos.hf_shift (hs : ∀ a, s (s a) = a) (hJ : ∀ i j, s (J j i) = J i j) (u x : ι → A) (c : A)
    (hxx : hform s J x x = 0) :
    hform s J (u + c • x) (u + c • x) =
      hform s J u u + c * s (hform s J x u) + s c * hform s J x u := by sorry
