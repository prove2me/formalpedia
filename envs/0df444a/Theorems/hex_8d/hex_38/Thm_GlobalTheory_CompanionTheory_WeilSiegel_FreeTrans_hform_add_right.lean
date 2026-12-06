-- Prove2me | Theorems.hex_8d.hex_38.Thm_GlobalTheory_CompanionTheory_WeilSiegel_FreeTrans_hform_add_right
-- name    : GlobalTheory.CompanionTheory.WeilSiegel.FreeTrans.hform_add_right
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:08:05.517233+00:00
-- url     : https://prove2.me/theorems/8d38ce0a-0f32-5f34-941d-3b91aaaf7e6d
-- title:
--   Free Trans: hform add right
-- statement:
--   The Free Trans construction uses the hform add right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsotropicFreeVectorsSameGram.lean#L20-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsotropicFreeVectorsSameGram.lean#L20-L22

import Mathlib
import Definitions.hex_03.hex_df.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianFormPrimitiveVectorPairingStatement
import Definitions.hex_26.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HypOneZeroZero
import Definitions.hex_b8.hex_9e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_HermitianMatricesLocallyCompactBorel
import Definitions.hex_db.hex_3b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_WittExtensionArtinianRingStatement
import Definitions.hex_b6.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LinearlyIndependentFramesOpen
import Definitions.hex_18.hex_60.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsotropicFreeVectorsSameGram
import Theorems.hex_87.hex_04.Thm_GlobalTheory_CompanionTheory_SW_UnitRep_hform_add_right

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

theorem GlobalTheory.CompanionTheory.WeilSiegel.FreeTrans.hform_add_right (x y z : Fin n → A) :
    hform s J x (y + z) = hform s J x y + hform s J x z := by sorry
