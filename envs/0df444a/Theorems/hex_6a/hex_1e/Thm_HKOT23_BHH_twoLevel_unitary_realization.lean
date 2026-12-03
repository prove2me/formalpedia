-- Prove2me | Theorems.hex_6a.hex_1e.Thm_HKOT23_BHH_twoLevel_unitary_realization
-- name    : HKOT23.BHH.twoLevel_unitary_realization
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T22:12:36.633086+00:00
-- url     : https://prove2.me/theorems/6a1e8b83-568a-569b-99cb-4d77a8d67d4c
-- title:
--   Realization of an arbitrary computational-basis two-level unitary
-- statement:
--   Let $n\in\mathbb N$, let $e:\{0,1\}\hookrightarrow\{0,1\}^{n+1}$ select two distinct computational basis states, and let $U\in\mathrm U(2)$. There exists an $(n+1)$-qubit unitary $W$ in $\operatorname{smallGateGeneratedGroup}(n+1)$ such that
--   $$W_{e(t),e(s)}=U_{t,s}\quad(t,s\in\{0,1\}),\qquad W_{x,y}=\delta_{x,y}\quad(x\notin\operatorname{ran}e\ \text{or}\ y\notin\operatorname{ran}e).$$
--
--   This realizes every two-level rotation by the allowed small gates, providing the synthesis input for full unitary generation.
-- source:
--   Local proved source: [Solutions/HKOT23TwoLevelRealization.lean, lines 25–69](/home/krivi/internship/lean/Solutions/HKOT23TwoLevelRealization.lean:25) (source module Solutions.HKOT23TwoLevelRealization). Barenco et al., Elementary gates for quantum computation, https://arxiv.org/abs/quant-ph/9503016; local exact-generation support for BHH16 Lemma 17 and HKOT23 Appendix C.

import Definitions.hex_f4.hex_63.Def_HKOT23Verified_HKOT23BasisPermutations
import Definitions.hex_91.hex_e0.Def_HKOT23Verified_HKOT23ControlledRegister
import Definitions.hex_67.hex_19.Def_HKOT23Verified_HKOT23GateGeneratedGroup
import Definitions.hex_3d.hex_0d.Def_HKOT23Verified_HKOT23HypercubeSwaps
import Definitions.hex_3c.hex_41.Def_HKOT23Verified_HKOT23PatternControlledGate
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_31.hex_5c.Def_QuantumLTF_Membership_Supplement_symBand54
import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Mathlib
import Mathlib.GroupTheory.Perm.ClosureSwap
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Logic.Equiv.Fintype
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_d9.hex_00.Thm_HKOT23_BHH_basis_swap_mem_of_support
import Theorems.hex_3d.hex_57.Thm_HKOT23_BHH_multiControlUnitary_mem_smallGate
import Theorems.hex_fa.hex_76.Thm_HKOT23_BHH_patternControlUnitary_entry
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open QAlgorithms
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem HKOT23.BHH.twoLevel_unitary_realization {n : ℕ} (e : Bool ↪ Qubits (n+1))
    (U : Matrix.unitaryGroup Bool ℂ) :
    ∃ W : Matrix.unitaryGroup (Qubits (n+1)) ℂ,
      W ∈ HKOT23.BHH.smallGateGeneratedGroup (n+1) ∧
      (∀ t u,W.val (e t) (e u)=U.val t u) ∧
      (∀ x y,x ∉ Set.range e ∨ y ∉ Set.range e →
        W.val x y=(1:Matrix (Qubits (n+1)) (Qubits (n+1)) ℂ) x y) := by sorry
