-- Prove2me | Theorems.hex_84.hex_ab.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_exists_weylBasis
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.exists_weylBasis
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T16:46:25.718302+00:00
-- url     : https://prove2.me/theorems/84abc78d-e917-580b-9667-e17b6fc84cd5
-- title:
--   Trace Integrality: exists weyl Basis
-- statement:
--   The Trace Integrality construction uses the exists weyl Basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PZBasis.lean#L286-L289
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PZBasis.lean#L286-L289

import Mathlib
import Definitions.hex_51.hex_38.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PColStd
import Definitions.hex_ff.hex_ac.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_KronDetScalar
import Definitions.hex_9d.hex_07.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StandardSlopeBound_Inhabit
import Definitions.hex_9f.hex_71.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StandardSlopeBound_GramMatrixDuality
import Definitions.hex_59.hex_71.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP
import Definitions.hex_87.hex_03.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PZBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module MvPolynomial
open scoped Matrix TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.MainNotions.flipTwoThree Formalism.GradedWeylDivisibility
open Formalism.REAL (fockF)

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.exists_weylBasis (N : ℕ) (ν : Fin N → ℕ) (hν : Antitone ν) :
    ∃ (r : ℕ) (_ : Basis (Fin r) ℤ (weyl ℤ N N le_rfl ν)), 0 < r := by sorry
