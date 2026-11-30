-- Prove2me | Theorems.hex_71.hex_f9.Thm_GlobalTheory_RealCoordCusp_gm_eq
-- name    : GlobalTheory.RealCoordCusp.gm_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T01:55:43.919139+00:00
-- url     : https://prove2.me/theorems/71f92d2b-089d-5903-bbf9-63d820283a49
-- title:
--   Real Coord Cusp: gm eq
-- statement:
--   The Real Coord Cusp construction uses the gm eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/CuspIntegralBasisCovolumeConstant.lean#L112-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/CuspIntegralBasisCovolumeConstant.lean#L112-L120

import Mathlib
import Definitions.hex_e9.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsRealCoord
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_da.hex_83.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_TauReduction_BlockGramReduction_BlockDiagonalMulVecApply
import Definitions.hex_59.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CuspIntegralBasisCovolumeConstant
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix Formalism.MainNotions.S GlobalTheory.CuspGeo GlobalTheory.ClassFin
open scoped Topology
open GlobalTheory GlobalTheory.RealCoordCusp
variable (I : AutInst)

theorem GlobalTheory.RealCoordCusp.gm_eq {N : ℕ} (ρ : (InfinitePlace I.F → Fin I.n → ℂ) ≃ₗ[ℝ] (Fin N → ℝ)) (y : I.Ginf)
    (e : Fin N → Fin I.n → I.E) :
    gm I ρ y e = LinearMap.toMatrix' (ρ.toLinearMap ∘ₗ bm I y ∘ₗ ρ.symm.toLinearMap) * gm I ρ 1 e := by sorry
