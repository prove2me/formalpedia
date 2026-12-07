-- Prove2me | Theorems.hex_c5.hex_aa.Thm_GlobalTheory_T_smul_detSpan_sup_le_detSpan_lattice
-- name    : GlobalTheory.T.smul_detSpan_sup_le_detSpan_lattice
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-07T18:57:50.090317+00:00
-- url     : https://prove2.me/theorems/c5aa465f-6658-5e31-b85c-339895c9c9a6
-- title:
--   T: smul det Span sup le det Span lattice
-- statement:
--   The T construction uses the smul det Span sup le det Span lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmulDetSpanSupLeDetSpanLatticeStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmulDetSpanSupLeDetSpanLatticeStatement.lean#L8-L9

import Mathlib
import Definitions.hex_01.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmulDetSpanSupLeDetSpanLattice
import Definitions.hex_d8.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HermSysHypOneLeLambdaZero
import Definitions.hex_a0.hex_1b.Def_ReciprocityTheory_SemistableReduction_TorusL2CauchyInequality
import Definitions.hex_bf.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmulDetSpanSupLeDetSpanLatticeStatement
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial ReciprocityTheory.MultiplicativeHeights ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory GlobalTheory.ChowHt GlobalTheory.Adelic GlobalTheory.HermTools GlobalTheory.HilbertSamuel GlobalTheory.HSChoice GlobalTheory.HSShort
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.smul_detSpan_sup_le_detSpan_lattice : ∀ (F V : Type) [Field F] [NumberField F] [AddCommGroup V] [Module F V] [Module (𝓞 F) V] [IsScalarTower (𝓞 F) F V] (d : ℕ) (b : Module.Basis (Fin d) F V) (N : Submodule (𝓞 F) V) (u : V) (π : 𝓞 F), π • u ∈ N → ∀ y ∈ Submodule.span (𝓞 F) {y | ∃ v : Fin d → V, (∀ i, v i ∈ N ⊔ Submodule.span (𝓞 F) {u}) ∧ y = b.det v}, π • y ∈ Submodule.span (𝓞 F) {y | ∃ v : Fin d → V, (∀ i, v i ∈ N) ∧ y = b.det v} := by sorry
