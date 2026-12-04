-- Prove2me | Theorems.hex_d7.hex_a0.Thm_GlobalTheory_Pst_span_letterMk
-- name    : GlobalTheory.Pst.span_letterMk
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T11:01:59.050859+00:00
-- url     : https://prove2.me/theorems/d7a0189b-cc7a-5f93-b051-901f529cedec
-- title:
--   Pst: span letter Mk
-- statement:
--   The Pst construction uses the span letter Mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/FiniteDimensionalLetter.lean#L49-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/FiniteDimensionalLetter.lean#L49-L56

import Mathlib
import Definitions.hex_49.hex_8d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EqOfPowEqOneOfNormSubLt
import Definitions.hex_00.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFrobeniusSemisimplification
import Definitions.hex_10.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsNilpotentZpowSubOne
import Definitions.hex_23.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpanMkQOneTmul
import Definitions.hex_df.hex_26.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FiniteDimensionalLetter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Polynomial TensorProduct Module
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.WeilDeligne
open GlobalTheory GlobalTheory.Pst
variable {LL U D : Type} [Field LL] [Field U] [AddCommGroup D] [Module LL D] (m : U →+* End LL D)
  (F : Type) [Field F] [Algebra LL F] (τ : U →+* F)

theorem GlobalTheory.Pst.span_letterMk : Submodule.span F (Set.range (letterMk m F τ)) = ⊤ := by sorry
