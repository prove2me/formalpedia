-- Prove2me | Theorems.hex_cf.hex_90.Thm_GlobalTheory_T_cayley_unitaryTorus_inv_det_integral_order
-- name    : GlobalTheory.T.cayley_unitaryTorus_inv_det_integral_order
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:25:59.014764+00:00
-- url     : https://prove2.me/theorems/cf90f7f8-8abc-5931-8fd8-091012987873
-- title:
--   T: cayley unitary Torus inv det integral order
-- statement:
--   The T construction uses the cayley unitary Torus inv det integral order property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CayleyUnitaryTorusInvDetIntegralOrderStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CayleyUnitaryTorusInvDetIntegralOrderStatement.lean#L12-L13

import Mathlib
import Definitions.hex_04.hex_23.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CayleyUnitaryTorusInvDetIntegralOrder
import Mathlib
import Definitions.hex_da.hex_24.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsPairingSingleNe
import Definitions.hex_a9.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CayleyUnitaryTorusInvDetIntegralOrderStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.UG GlobalTheory.Hk3 GlobalTheory.FinWeil GlobalTheory.SphTheta ValuativeRel Classical
open GlobalTheory.LFun (HasSatU IsSatVecU heckeVec)
open GlobalTheory.LGrp (bcParam extProd)
open GlobalTheory.WeilM (UG IsQuad Darboux symp sbClass SB IsWeilB IsWeilPair TestClass schr dbl diagCols)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalThetaInertPlace (str chi IsUnramAdd)
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.cayley_unitaryTorus_inv_det_integral_order : ∀ (L : Type) [Field L] [Valued L (WithZero (Multiplicative ℤ))] (ϖ : L) (σ : L →+* L) (q : ℕ), IsUnramInv ϖ σ q → Valued.v (2 : L) = 1 → ∀ (n' : ℕ) (k : Fin (n' / 2)) (t : GU σ n'), t.1.1 = tMat ϖ n' (n' / 2) (Pi.single k 1) → (1 + (t⁻¹).1.1).det ≠ 0 ∧ (1 + (t⁻¹).1.1)⁻¹ ∈ intMat L (Fin n') (Fin n') ∧ ordL (1 + (t⁻¹).1.1).det = -1 := by sorry
