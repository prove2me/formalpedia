-- Prove2me | Theorems.hex_bc.hex_5a.Thm_ComparatorChallenges_Paper1_operatorConcaveOn_rpow_Ici
-- name    : ComparatorChallenges.Paper1.operatorConcaveOn_rpow_Ici
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T03:53:31.590656+00:00
-- url     : https://prove2.me/theorems/bc5a6f01-b333-502b-93b6-2fec1af1775d
-- title:
--   Paper1: operator Concave On rpow Ici
-- statement:
--   The Paper1 construction uses the operator Concave On rpow Ici property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/ComparatorChallenges/Paper1Solution.lean#L109-L115
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/ComparatorChallenges/Paper1Solution.lean#L109-L115

import Definitions.hex_22.hex_9b.Def_Quantum_QuantumEntropy_VonNeumann_SSA
import Definitions.hex_50.hex_45.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneLimit
import Definitions.hex_36.hex_00.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupportLimit
import Definitions.hex_10.hex_98.Def_Quantum_QuantumEntropy_SandwichedRenyi_TripartiteSSA
import Definitions.hex_70.hex_45.Def_Quantum_TraceInequality_JensenOperatorInequalityInterval
import Definitions.hex_7d.hex_8b.Def_Quantum_TraceInequality_LownerHeinz_GlobalDegeneracy
import Definitions.hex_47.hex_86.Def_Quantum_TraceInequality_JensenOperatorInequalityFinite
import Definitions.hex_2f.hex_7f.Def_Quantum_QuantumEntropy_SandwichedRenyi_Theorem1
import Definitions.hex_94.hex_06.Def_Quantum_QuantumMechanics_Channel_Equivalence
import Definitions.hex_3f.hex_98.Def_Quantum_TraceInequality_LownerHeinz_RpowZeroOne
import Definitions.hex_8e.hex_6b.Def_Quantum_TraceInequality_LownerHeinz_RpowOneTwo
import Definitions.hex_c4.hex_ba.Def_Quantum_TraceInequality_LownerHeinz_NegPow
import Definitions.hex_96.hex_17.Def_Quantum_TraceInequality_JensenOperatorInequality
import Definitions.hex_31.hex_ac.Def_Quantum_TraceInequality_GeneralizedPerspectiveFunction
import Definitions.hex_87.hex_fb.Def_Quantum_TraceInequality_LiebAndo_LinearMapsCore
import Definitions.hex_80.hex_d8.Def_Quantum_QuantumEntropy_SandwichedRenyi_NonNeg_Monotonicity
import Definitions.hex_95.hex_31.Def_ComparatorChallenges_Paper1Solution
import Theorems.hex_fe.hex_50.Thm_LownerHeinzCore_Spectral_operatorConcaveOn_rpow_Ici
import Theorems.hex_04.hex_07.Thm_LownerHeinzCore_operatorConcaveOn_rpow_Ici

set_option autoImplicit true
open ComparatorChallenges ComparatorChallenges.Paper1
open QuantumState
open TensorProduct
open scoped ComplexOrder MatrixOrder Topology
universe u v w
attribute [local instance 2000] NormedAlgebra.toAlgebra

theorem ComparatorChallenges.Paper1.operatorConcaveOn_rpow_Ici
    {𝓐 : Type u} [CStarAlgebra 𝓐] [PartialOrder 𝓐] [StarOrderedRing 𝓐]
    [Nontrivial 𝓐] [NonnegSpectrumClass ℝ 𝓐]
    (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    LownerHeinzCore.OperatorConcaveOn (𝓐 := 𝓐) (Set.Ici (0 : ℝ))
      (fun x ↦ x ^ p) := by sorry
