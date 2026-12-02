-- Prove2me | Theorems.hex_a6.hex_b1.Thm_ComparatorChallenges_Paper1_jointlyConvexOn_andoTraceMap_pdSetLM
-- name    : ComparatorChallenges.Paper1.jointlyConvexOn_andoTraceMap_pdSetLM
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T03:54:14.858396+00:00
-- url     : https://prove2.me/theorems/a6b1da0e-08bf-5f4f-87f0-252b7658da31
-- title:
--   Paper1: jointly Convex On ando Trace Map pd Set LM
-- statement:
--   The Paper1 construction uses the jointly Convex On ando Trace Map pd Set LM property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/ComparatorChallenges/Paper1Solution.lean#L202-L211
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/ComparatorChallenges/Paper1Solution.lean#L202-L211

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
import Theorems.hex_37.hex_db.Thm_LiebAndoTrace_jointlyConvexOn_andoTraceMap_pdSetLM

set_option autoImplicit true
open ComparatorChallenges ComparatorChallenges.Paper1
open QuantumState
open TensorProduct
open scoped ComplexOrder MatrixOrder Topology
universe u v w
attribute [local instance 2000] NormedAlgebra.toAlgebra
attribute [local instance 2000]
  NormedSpace.toModule NormedSpace.complexToReal NonUnitalCStarAlgebra.toNormedSpace

theorem ComparatorChallenges.Paper1.jointlyConvexOn_andoTraceMap_pdSetLM
    {ℋ : Type u} [Qudit ℋ] [Nontrivial ℋ]
    {q r : ℝ} (hq1 : 1 ≤ q) (hq2 : q ≤ 2)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hqr : 1 ≤ q - r)
    (K : L ℋ) :
    GeneralizedPerspectiveFunction.JointlyConvexOn
      SandwichedRenyiRelativeEntropy.pdSetLM
      SandwichedRenyiRelativeEntropy.pdSetLM
      (LiebAndoTrace.andoTraceMap q r K) := by sorry
