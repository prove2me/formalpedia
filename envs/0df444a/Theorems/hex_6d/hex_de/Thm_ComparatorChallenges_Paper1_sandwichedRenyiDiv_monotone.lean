-- Prove2me | Theorems.hex_6d.hex_de.Thm_ComparatorChallenges_Paper1_sandwichedRenyiDiv_monotone
-- name    : ComparatorChallenges.Paper1.sandwichedRenyiDiv_monotone
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T03:54:16.075722+00:00
-- url     : https://prove2.me/theorems/6dde5d14-b7a6-5381-971e-0849ca791513
-- title:
--   Paper1: sandwiched Renyi Div monotone
-- statement:
--   The Paper1 construction uses the sandwiched Renyi Div monotone property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/ComparatorChallenges/Paper1Solution.lean#L215-L228
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/ComparatorChallenges/Paper1Solution.lean#L215-L228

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
import Theorems.hex_07.hex_45.Thm_SandwichedRenyiRelativeEntropy_sandwichedRenyiDiv_monotone

set_option autoImplicit true
open ComparatorChallenges ComparatorChallenges.Paper1
open QuantumState
open TensorProduct
open scoped ComplexOrder MatrixOrder Topology
universe u v w
attribute [local instance 2000] NormedAlgebra.toAlgebra

theorem ComparatorChallenges.Paper1.sandwichedRenyiDiv_monotone
    {ℋ : Type u} [Qudit ℋ] [Nontrivial ℋ]
    {𝒦 : Type u} [Qudit 𝒦] [Nontrivial 𝒦]
    (Φ : QuantumChannel.CPTP ℋ 𝒦)
    {α : ℝ} (hα_ge : (1 : ℝ) / 2 ≤ α) (hα_ne1 : α ≠ 1)
    {ρ σ : L ℋ}
    (hρ : ρ ∈ SandwichedRenyiRelativeEntropy.pdSetLM)
    (hσ : σ ∈ SandwichedRenyiRelativeEntropy.pdSetLM)
    (hΦρ : Φ.toFun ρ ∈ SandwichedRenyiRelativeEntropy.pdSetLM)
    (hΦσ : Φ.toFun σ ∈ SandwichedRenyiRelativeEntropy.pdSetLM) :
    SandwichedRenyiRelativeEntropy.sandwichedRenyiDiv α (Φ.toFun ρ) (Φ.toFun σ) ≤
      SandwichedRenyiRelativeEntropy.sandwichedRenyiDiv α ρ σ := by sorry
