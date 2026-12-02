-- Prove2me | Theorems.hex_8c.hex_eb.Thm_GlobalTheory_CartanOne_comm_el
-- name    : GlobalTheory.CartanOne.comm_el
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T10:37:36.127646+00:00
-- url     : https://prove2.me/theorems/8cebfb84-e3b3-58ed-a6fb-b145799f9954
-- title:
--   Cartan One: comm el
-- statement:
--   The Cartan One construction uses the comm el property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CartanQuasiIsoOfLocalQuasiIsoBoundedBelowDescent.lean#L17-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CartanQuasiIsoOfLocalQuasiIsoBoundedBelowDescent.lean#L17-L18

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_fc.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartanZero
import Definitions.hex_30.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeMapFApply
import Definitions.hex_bf.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExactAtOfProd
import Definitions.hex_b3.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartanQuasiIsoOfLocalQuasiIsoBoundedBelowDescent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex TensorProduct GlobalTheory.EtC
open GlobalTheory GlobalTheory.CartanOne
variable {T : Type 1} [Category.{0} T]

theorem GlobalTheory.CartanOne.comm_el {A B : AbCx} (f : A ⟶ B) (n m : ℤ) (a : A.X n) : f.f m (A.d n m a) = B.d n m (f.f n a) := by sorry
