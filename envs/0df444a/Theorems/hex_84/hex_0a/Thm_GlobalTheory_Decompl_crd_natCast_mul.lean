-- Prove2me | Theorems.hex_84.hex_0a.Thm_GlobalTheory_Decompl_crd_natCast_mul
-- name    : GlobalTheory.Decompl.crd_natCast_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T14:59:47.00334+00:00
-- url     : https://prove2.me/theorems/840aaf75-ae59-5c24-bcb7-0cda7bdb56d5
-- title:
--   Decompl: crd nat Cast mul
-- statement:
--   The Decompl construction uses the crd nat Cast mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CoeffZeroEqZeroIff.lean#L153-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CoeffZeroEqZeroIff.lean#L153-L155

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

theorem GlobalTheory.Decompl.crd_natCast_mul (n : ℕ) (i : I) (x : O ⊗[Z] W) :
    crd b i ((n : O ⊗[Z] W) * x) = (n : W) * crd b i x := by sorry
