-- Prove2me | Theorems.hex_76.hex_87.Thm_GlobalTheory_DetInv_perfectionEquiv_coeff
-- name    : GlobalTheory.DetInv.perfectionEquiv_coeff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T01:36:11.180421+00:00
-- url     : https://prove2.me/theorems/7687ae43-c603-5ad8-bafc-e495df51a9a0
-- title:
--   Det Inv: perfection Equiv coeff
-- statement:
--   The Det Inv construction uses the perfection Equiv coeff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TiltLiftOfRingAutomorphism.lean#L23-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TiltLiftOfRingAutomorphism.lean#L23-L26

import Mathlib
import Definitions.hex_6d.hex_8c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsDetEltOne
import Definitions.hex_e8.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FontaineThetaNatural
import Definitions.hex_41.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TiltLiftOfRingAutomorphism
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.DetInv

theorem GlobalTheory.DetInv.perfectionEquiv_coeff (p : ℕ) [Fact p.Prime] {R : Type} [CommRing R] [CharP R p]
    (e : R ≃+* R) (x : Perfection R p) (n : ℕ) :
    Perfection.coeff R p n (perfectionEquiv p e x) = e (Perfection.coeff R p n x) := by sorry
