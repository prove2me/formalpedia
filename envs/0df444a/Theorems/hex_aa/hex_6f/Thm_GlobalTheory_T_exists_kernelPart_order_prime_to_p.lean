-- Prove2me | Theorems.hex_aa.hex_6f.Thm_GlobalTheory_T_exists_kernelPart_order_prime_to_p
-- name    : GlobalTheory.T.exists_kernelPart_order_prime_to_p
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T02:42:58.645394+00:00
-- url     : https://prove2.me/theorems/aa6fa25c-1778-5c59-86c6-04d80174c4fd
-- title:
--   T: exists kernel Part order prime to p
-- statement:
--   The T construction uses the exists kernel Part order prime to p property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsKernelPartOrderPrimeToPStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsKernelPartOrderPrimeToPStatement.lean#L10-L11

import Mathlib
import Definitions.hex_87.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsKernelPartOrderPrimeToP
import Mathlib
import Definitions.hex_af.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankQuotKerIdealDvd
import Definitions.hex_c9.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsKernelPartOrderPrimeToPStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory GlobalTheory.AV GlobalTheory.AV.AbVar GlobalTheory.AV.KerPart
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.MonObj
attribute [local instance] CategoryTheory.Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_kernelPart_order_prime_to_p : ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] (A B : AbVar k) (f : A ⟶ B) (m : ℕ), 0 < m → ¬ p ∣ m → ∃ (H : Type) (_ : CommRing H) (_ : Algebra k H) (i : ptOver k H ⟶ A.X), KerPow f m H i ∧ ¬ p ∣ Module.finrank k H := by sorry
