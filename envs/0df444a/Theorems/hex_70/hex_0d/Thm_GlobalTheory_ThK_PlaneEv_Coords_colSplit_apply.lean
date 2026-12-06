-- Prove2me | Theorems.hex_70.hex_0d.Thm_GlobalTheory_ThK_PlaneEv_Coords_colSplit_apply
-- name    : GlobalTheory.ThK.PlaneEv.Coords.colSplit_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T06:58:59.985652+00:00
-- url     : https://prove2.me/theorems/700de261-2130-5cdf-992d-4aebeca63e61
-- title:
--   Coords: col Split apply
-- statement:
--   The Coords construction uses the col Split apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPlaneDarbouxCoordinatesExist.lean#L37-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPlaneDarbouxCoordinatesExist.lean#L37-L38

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_07.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaneZeroInsertionLinearApply
import Definitions.hex_2e.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRationalDarbouxHermitianTensorAdeles
import Definitions.hex_b2.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneBasisChangeMatrixStatement
import Definitions.hex_c4.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicBasisMatrixGramStatement
import Definitions.hex_16.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticFormRightMulTransposeStatement
import Definitions.hex_b4.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockGramMatrixOrthogonalSumStatement
import Definitions.hex_6b.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuadraticTraceFormCoordinatesStatement
import Definitions.hex_82.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneDarbouxCoordinatesExist
import Theorems.hex_77.hex_62.Thm_GlobalTheory_Orb_IsRegClosed_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.PlaneEv
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.PlaneEv GlobalTheory.ThK.PlaneEv.Coords
variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A] {n d₁ : ℕ}

theorem GlobalTheory.ThK.PlaneEv.Coords.colSplit_apply (Y : Matrix (Fin n) (Fin (d₁ + 2)) A) : colSplit (R := R) Y =
    (Matrix.of fun i a => Y i (Fin.castAdd 2 a), (fun i => Y i (Fin.natAdd d₁ 1), fun i => Y i (Fin.natAdd d₁ 0))) := by sorry

attribute [defeq] GlobalTheory.ThK.PlaneEv.Coords.colSplit_apply
