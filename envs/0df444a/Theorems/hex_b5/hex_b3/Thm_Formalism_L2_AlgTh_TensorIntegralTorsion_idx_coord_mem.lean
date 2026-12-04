-- Prove2me | Theorems.hex_b5.hex_b3.Thm_Formalism_L2_AlgTh_TensorIntegralTorsion_idx_coord_mem
-- name    : Formalism.L2.AlgTh.TensorIntegralTorsion.idx_coord_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T15:58:36.069347+00:00
-- url     : https://prove2.me/theorems/b5b38d95-be4f-5991-8664-1f3180115e81
-- title:
--   Tensor Integral Torsion: idx coord mem
-- statement:
--   The Tensor Integral Torsion construction uses the idx coord mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/AlgebraicTheory/AlgebraicTheoryProofs/TensZEt.lean#L56-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/AlgebraicTheory/AlgebraicTheoryProofs/TensZEt.lean#L56-L63

import Definitions.hex_6b.hex_61.Def_Formalism_LocalToGlobal_AlgebraicTheory_StatementC
import Definitions.hex_f5.hex_3e.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_IntOpTwoFreeOf
import Definitions.hex_cd.hex_38.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_TensZEt
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_a5.hex_79.Thm_Formalism_L2_Th1_H_IsQuadFn_pow4

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.AlgTh
open Formalism.L2.Th1.H (cmL CmOK matH stdH stdLat blk4 pow4 imgLat relIdx IsIsom IsSelfDual Th alphaQ kernel4 opU taylorMv)
open Formalism.L2.Th1.Top (IsLatH thetaZ)
open Formalism.L2.Th1.G (linSub)
open Formalism.L2.Th1.CM (omegaK)
open Formalism.L2.AlgTh.TensorIntegralTorsion

theorem Formalism.L2.AlgTh.TensorIntegralTorsion.idx_coord_mem (L : PeriodPair) {m : Type} (Λb : AddSubgroup (m → ℂ)) (v : m → ℂ) (hv : v ∈ Λb) (w : m) :
    (relIdx (stdLat L m) Λb : ℂ) * v w ∈ L.lattice := by sorry
