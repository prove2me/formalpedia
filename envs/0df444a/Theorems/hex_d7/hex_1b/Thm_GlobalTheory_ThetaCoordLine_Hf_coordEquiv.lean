-- Prove2me | Theorems.hex_d7.hex_1b.Thm_GlobalTheory_ThetaCoordLine_Hf_coordEquiv
-- name    : GlobalTheory.ThetaCoordLine.Hf_coordEquiv
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:06:14.346015+00:00
-- url     : https://prove2.me/theorems/d71b355f-3f1c-52b7-b73c-905ff5f5a6b9
-- title:
--   Theta Coord Line: Hf coord Equiv
-- statement:
--   The Theta Coord Line construction uses the Hf coord Equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ThetaFunctionSelfDualExistsEqSmul.lean#L25-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ThetaFunctionSelfDualExistsEqSmul.lean#L25-L36

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_f7.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsImEqLattice
import Definitions.hex_c9.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaFunctionSelfDualExistsEqSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
open GlobalTheory GlobalTheory.ThetaCoordLine
open Matrix
open scoped ComplexOrder

theorem GlobalTheory.ThetaCoordLine.Hf_coordEquiv (D : D7) (T : Tor D) (N N' g : ℕ) (e : D.what₂.Tau × Fin N' × Fin N ≃ Fin g)
    (z a : Fin g → ℂ) :
    star a ⬝ᵥ ((area T.abelian₂)⁻¹ • (1 : Matrix (Fin g) (Fin g) ℂ)).mulVec z =
      Hf D T (coordEquiv D N N' g e z) (coordEquiv D N N' g e a) := by sorry
