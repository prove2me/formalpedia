-- Prove2me | Theorems.hex_50.hex_a2.Thm_PositivityTheory_SiegelWeilFormula_KK_frame_block_pairing_sign
-- name    : PositivityTheory.SiegelWeilFormula.KK.frame_block_pairing_sign
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:14:15.337987+00:00
-- url     : https://prove2.me/theorems/50a26c96-90e7-5c49-806e-cabba0f23fa9
-- title:
--   KK: frame block pairing sign
-- statement:
--   The KK construction uses the frame block pairing sign property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/KFiniteVectors/FrameBlockPairingSign.lean#L30-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/KFiniteVectors/FrameBlockPairingSign.lean#L30-L37

import Definitions.hex_43.hex_2b.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_KFiniteVectors_CommuteOfUnitaryConjugate
import Definitions.hex_0b.hex_9c.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_KFiniteVectors_FrameBlockPairingSign
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix SchwartzMap Classical Pointwise
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.KK
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open Matrix
variable {m n : ℕ}

theorem PositivityTheory.SiegelWeilFormula.KK.frame_block_pairing_sign {C bw : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ} {ε : ℤˣ} (hJ : bwᵀ * C * bw.map star = jE n ε) :
    (bw.toCols₂)ᵀ * C * (bw.toCols₁).map star = ((ε : ℤ) : ℂ) • 1 := by sorry
