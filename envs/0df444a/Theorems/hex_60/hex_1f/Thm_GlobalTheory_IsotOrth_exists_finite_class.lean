-- Prove2me | Theorems.hex_60.hex_1f.Thm_GlobalTheory_IsotOrth_exists_finite_class
-- name    : GlobalTheory.IsotOrth.exists_finite_class
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T16:40:11.854101+00:00
-- url     : https://prove2.me/theorems/601f58ce-25bc-5bcf-9c4b-f4fb7958c1d2
-- title:
--   Isot Orth: exists finite class
-- statement:
--   The Isot Orth construction uses the exists finite class property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsFiniteClass.lean#L73-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsFiniteClass.lean#L73-L121

import Mathlib
import Definitions.hex_97.hex_93.Def_Formalism_LocalToGlobal_IndefiniteReal_ConjSubConjSub
import Definitions.hex_b9.hex_7f.Def_Formalism_LocalToGlobal_GaloisLevelStructure_TiedHecke
import Definitions.hex_96.hex_bc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdicIntegersCompact_IsCompactAdicCompletionIntegers
import Definitions.hex_3c.hex_20.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsFiniteClass
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.L2 Formalism.L2.NG Formalism.AUTREP Formalism.IndefR.principalLevelFrame
open NumberField IsDedekindDomain
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.IsotOrth
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.IsotOrth.exists_finite_class (M : ℕ) (hM : 0 < M) :
    ∃ (Q : Type) (_ : Finite Q) (c : intT F E → Q), ∀ a b, c a = c b →
      ∃ y : intT F E, a - b = (M : intT F E) * y := by sorry
