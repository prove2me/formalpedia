-- Prove2me | Theorems.hex_70.hex_f3.Thm_GlobalTheory_Decompl_crd_tmul
-- name    : GlobalTheory.Decompl.crd_tmul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T14:58:21.856357+00:00
-- url     : https://prove2.me/theorems/70f381fb-2afd-51fe-b903-020b1102cfa9
-- title:
--   Decompl: crd tmul
-- statement:
--   The Decompl construction uses the crd tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CoeffZeroEqZeroIff.lean#L118-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CoeffZeroEqZeroIff.lean#L118-L118

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_32.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsAlgClosedTiltFieldAndValuationRing
import Definitions.hex_eb.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffZeroEqZeroIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.Decompl
variable {l : ℕ} [Fact l.Prime]
variable {Z O : Type} [CommRing Z] [CommRing O] [Algebra Z O] {I : Type} [Fintype I]
  (b : Module.Basis I Z O) {W W' : Type} [CommRing W] [Algebra Z W] [CommRing W'] [Algebra Z W']
omit [Fintype I]

theorem GlobalTheory.Decompl.crd_tmul (i : I) (o : O) (w : W) : crd b i (o ⊗ₜ[Z] w) = b.repr o i • w := by sorry

attribute [defeq] GlobalTheory.Decompl.crd_tmul
