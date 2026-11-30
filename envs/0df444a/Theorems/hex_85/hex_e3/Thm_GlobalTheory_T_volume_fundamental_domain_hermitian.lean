-- Prove2me | Theorems.hex_85.hex_e3.Thm_GlobalTheory_T_volume_fundamental_domain_hermitian
-- name    : GlobalTheory.T.volume_fundamental_domain_hermitian
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T21:32:56.809512+00:00
-- url     : https://prove2.me/theorems/85e3f5f9-4747-5d02-8467-b0ee75f3f421
-- title:
--   T: volume fundamental domain hermitian
-- statement:
--   The T construction uses the volume fundamental domain hermitian property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VolumeFundamentalDomainHermitianStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VolumeFundamentalDomainHermitianStatement.lean#L7-L8

import Mathlib
import Definitions.hex_2b.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VolumeFundamentalDomainHermitian
import Mathlib
import Definitions.hex_c1.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VolumeFundamentalDomainHermitianStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped ComplexOrder
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.volume_fundamental_domain_hermitian : ∀ (g : ℕ) (Λ : Submodule ℤ (Fin g → ℂ)) [DiscreteTopology Λ] (Hm : Matrix (Fin g) (Fin g) ℂ) (Ef : LinearMap.BilinForm ℤ Λ) (Fd : Set (Fin g → ℂ)), Submodule.span ℝ (Λ : Set (Fin g → ℂ)) = ⊤ → Hm.PosDef → (∀ a b : Λ, (Ef a b : ℝ) = ((a : Fin g → ℂ) ⬝ᵥ Hm.mulVec (star (b : Fin g → ℂ))).im) → Function.Bijective Ef → IsAddFundamentalDomain Λ Fd volume → volume Fd = ENNReal.ofReal (1 / Hm.det.re) := by sorry
