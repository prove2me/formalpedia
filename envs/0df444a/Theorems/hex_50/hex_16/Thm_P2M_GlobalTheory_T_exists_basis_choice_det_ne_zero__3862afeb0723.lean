-- Prove2me | Theorems.hex_50.hex_16.Thm_P2M_GlobalTheory_T_exists_basis_choice_det_ne_zero__3862afeb0723
-- name    : P2M_GlobalTheory_T_exists_basis_choice_det_ne_zero__3862afeb0723
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-07T18:58:07.135483+00:00
-- url     : https://prove2.me/theorems/50165ecf-da05-5d8b-b6d5-58dbd8bbb506
-- title:
--   P2 M Global Theory T exists basis choice det ne zero  3862afeb0723: P2 M Global Theory T exists basis choice det ne zero  3862afeb0723
-- statement:
--   The P2 M Global Theory T exists basis choice det ne zero  3862afeb0723 construction uses the P2 M Global Theory T exists basis choice det ne zero  3862afeb0723 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBasisChoiceDetNeZeroStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBasisChoiceDetNeZeroStatement.lean#L9-L10

import Mathlib
import Definitions.hex_31.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBasisChoiceDetNeZero
import Mathlib
import Definitions.hex_d8.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HermSysHypOneLeLambdaZero
import Definitions.hex_a0.hex_1b.Def_ReciprocityTheory_SemistableReduction_TorusL2CauchyInequality
import Definitions.hex_86.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBasisChoiceDetNeZeroStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_95.hex_3e.Thm_GlobalTheory_SS_FrobField_Q_res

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

theorem P2M_GlobalTheory_T_exists_basis_choice_det_ne_zero__3862afeb0723 : ∀ (F E A A' : Type) [Field F] [Field E] [Algebra F E] [AddCommGroup A] [Module F A] [AddCommGroup A'] [Module E A'] (ι : A →ₛₗ[algebraMap F E] A') (V : Submodule F A) (r δ : ℕ) (bb : Module.Basis (Fin r) F V) (res : A' →ₗ[E] (Fin δ → E)), (Submodule.span E (ι '' (V : Set A))).map res = ⊤ → ∃ σ : Fin δ → Fin r, (Matrix.of fun p' p => res (ι (bb (σ p))) p').det ≠ 0 := by sorry

alias «GlobalTheory».«T».«exists_basis_choice_det_ne_zero'» := P2M_GlobalTheory_T_exists_basis_choice_det_ne_zero__3862afeb0723
