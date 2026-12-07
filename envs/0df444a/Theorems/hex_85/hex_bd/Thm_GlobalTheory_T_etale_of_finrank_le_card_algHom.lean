-- Prove2me | Theorems.hex_85.hex_bd.Thm_GlobalTheory_T_etale_of_finrank_le_card_algHom
-- name    : GlobalTheory.T.etale_of_finrank_le_card_algHom
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-07T18:55:44.522096+00:00
-- url     : https://prove2.me/theorems/85bd3cb7-1dc2-5419-b48e-cc3c6246e3ea
-- title:
--   T: etale of finrank le card alg Hom
-- statement:
--   The T construction uses the etale of finrank le card alg Hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleOfFinrankLeCardAlgHomAlgebraicClosureStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleOfFinrankLeCardAlgHomAlgebraicClosureStatement.lean#L10-L11

import Mathlib
import Definitions.hex_53.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleOfFinrankLeCardAlgHomAlgebraicClosure
import Definitions.hex_63.hex_5e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JoinCastSucc
import Definitions.hex_a0.hex_1b.Def_ReciprocityTheory_SemistableReduction_TorusL2CauchyInequality
import Definitions.hex_61.hex_29.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_FramedLatticeZeroCycleHeight
import Definitions.hex_2f.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleOfFinrankLeCardAlgHomAlgebraicClosureStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial ReciprocityTheory.MultiplicativeHeights GlobalTheory GlobalTheory.ChowHt GlobalTheory.Adelic GlobalTheory.HSCore GlobalTheory.HSChoice
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.etale_of_finrank_le_card_algHom : ∀ (E R : Type) [Field E] [CommRing R] [Algebra E R] [Module.Finite E R], Finite (R →ₐ[E] AlgebraicClosure E) ∧ Nat.card (R →ₐ[E] AlgebraicClosure E) ≤ Module.finrank E R ∧ (Module.finrank E R ≤ Nat.card (R →ₐ[E] AlgebraicClosure E) → Algebra.Etale E R) := by sorry
