-- Prove2me | Theorems.hex_91.hex_83.Thm_GlobalTheory_Branching_Family_exists_poly_blockAct_coef
-- name    : GlobalTheory.Branching.Family.exists_poly_blockAct_coef
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T00:11:01.714288+00:00
-- url     : https://prove2.me/theorems/9183d705-5b68-5c21-8646-1ba7e4d2051f
-- title:
--   Family: exists poly block Act coef
-- statement:
--   The Family construction uses the exists poly block Act coef property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/EquivariantGLOfEquivariantUnitaryCoefficientSpac.lean#L14-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/EquivariantGLOfEquivariantUnitaryCoefficientSpac.lean#L14-L44

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_f4.hex_71.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_FiniteIntertwining
import Definitions.hex_b9.hex_93.Def_Formalism_LocalToGlobal_Columns_PolyFn
import Definitions.hex_a1.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EquivariantGLOfEquivariantUnitaryCoefficientSpac
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions Formalism.L2.DIV
open GlobalTheory GlobalTheory.Branching GlobalTheory.Branching.Family
variable {ι : Type} [Fintype ι]
omit [Fintype ι]

theorem GlobalTheory.Branching.Family.exists_poly_blockAct_coef {k : ℕ} (f : MvPolynomial (ι × Fin k × Fin k) ℂ)
    (l : Module.Dual ℂ (MvPolynomial (ι × Fin k × Fin k) ℂ)) :
    ∃ P : MvPolynomial (ι × Fin k × Fin k) ℂ, ∀ g : ι → Matrix (Fin k) (Fin k) ℂ,
      l (Formalism.GradedWeylDivisibility.blockAct ℂ g f) = eval (fun x => g x.1 x.2.1 x.2.2) P := by sorry
