-- Prove2me | Theorems.hex_c7.hex_d8.Thm_GlobalTheory_SphJet_vmstab_conj_thE
-- name    : GlobalTheory.SphJet.vmstab_conj_thE
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T02:06:16.061024+00:00
-- url     : https://prove2.me/theorems/c7d89b2a-e777-5b85-9a2a-b340a8f263e4
-- title:
--   Sph Jet: vmstab conj th E
-- statement:
--   The Sph Jet construction uses the vmstab conj th E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LowerKTypesPTensorStableUnderK.lean#L58-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LowerKTypesPTensorStableUnderK.lean#L58-L77

import Mathlib
import Definitions.hex_6c.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FunJetApply
import Definitions.hex_90.hex_10.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsKStableOnOfLieStableFiniteDim
import Definitions.hex_b8.hex_34.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LowerKTypesPTensorStableUnderK
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.SphJet
open scoped InnerProductSpace ComplexOrder Matrix.Norms.L2Operator
noncomputable section
open GlobalTheory GlobalTheory.SphJet
variable {n : ℕ}

theorem GlobalTheory.SphJet.vmstab_conj_thE {ε : Fin n → Bool} {k : Matrix (Fin n) (Fin n) ℂ} (h : k ∈ Formalism.REAL.Kset ε)
    (p : Fin n × Fin n) :
    k⁻¹ * thE ε p * k = ∑ q : Fin n × Fin n, (k p.1 q.1 * star (k p.2 q.2)) • thE ε q := by sorry
