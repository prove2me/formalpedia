-- Prove2me | Theorems.hex_c0.hex_28.Thm_GlobalTheory_CompanionTheory_WeilSiegel_FreeTrans_hform_smul_right
-- name    : GlobalTheory.CompanionTheory.WeilSiegel.FreeTrans.hform_smul_right
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:04:26.846946+00:00
-- url     : https://prove2.me/theorems/c028a1a1-03bc-5e3f-93bf-5596af821cc4
-- title:
--   Free Trans: hform smul right
-- statement:
--   The Free Trans construction uses the hform smul right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsotropicFreeVectorsSameGram.lean#L28-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsotropicFreeVectorsSameGram.lean#L28-L32

import Mathlib
import Definitions.hex_03.hex_df.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianFormPrimitiveVectorPairingStatement
import Definitions.hex_26.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HypOneZeroZero
import Definitions.hex_b8.hex_9e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_HermitianMatricesLocallyCompactBorel
import Definitions.hex_db.hex_3b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_WittExtensionArtinianRingStatement
import Definitions.hex_b6.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LinearlyIndependentFramesOpen
import Definitions.hex_18.hex_60.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsotropicFreeVectorsSameGram
import Theorems.hex_44.hex_1c.Thm_GlobalTheory_CompanionTheory_SW_Iwa_hform_smul_right
import Theorems.hex_b5.hex_2e.Thm_PIW_AdelicOrbitU_hform_smul_right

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeilSiegel GlobalTheory.CompanionTheory.WeilSiegel.FreeTrans
variable {A : Type} [CommRing A] {n : ℕ} (s : A →+* A) (J : Matrix (Fin n) (Fin n) A)

theorem GlobalTheory.CompanionTheory.WeilSiegel.FreeTrans.hform_smul_right (t : A) (x y : Fin n → A) :
    hform s J x (t • y) = t * hform s J x y := by sorry
