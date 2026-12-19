-- Prove2me | Theorems.hex_c0.hex_d4.Thm_GlobalTheory_T_finite_lTorsion_selmer_rank_two_adjoint
-- name    : GlobalTheory.T.finite_lTorsion_selmer_rank_two_adjoint
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T14:03:04.706397+00:00
-- url     : https://prove2.me/theorems/c0d44a4e-fdab-5dcd-ab24-55fd405c4db3
-- title:
--   T: finite l Torsion selmer rank two adjoint
-- statement:
--   The T construction uses the finite l Torsion selmer rank two adjoint property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FiniteLTorsionSelmerRankTwoAdjointStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FiniteLTorsionSelmerRankTwoAdjointStatement.lean#L8-L9

import Mathlib
import Definitions.hex_ea.hex_78.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteLTorsionSelmerRankTwoAdjoint
import Definitions.hex_98.hex_76.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PowMulMemAdd
import Definitions.hex_29.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteLTorsionSelmerRankTwoAdjointStatement
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker
import Theorems.hex_9f.hex_8f.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_ker
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open scoped Matrix
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.finite_lTorsion_selmer_rank_two_adjoint : GlobalTheory.Mem.LiteralAutomorphy.LitCoh → ∀ (l : ℕ) [Fact l.Prime] (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (S : Finset Pl) (A : ValuationSubring Ω) (W : R2 Ω l) (c : Coef l), ContainsAbove S l → Continuous W → (∀ s i j, mat W s i j ∈ c.O) → (∀ a ∈ (toGS Ω (S : Set Pl)).ker, W a = 1) → Finite {x : DivSel c W S A // l • x = 0} := by sorry
