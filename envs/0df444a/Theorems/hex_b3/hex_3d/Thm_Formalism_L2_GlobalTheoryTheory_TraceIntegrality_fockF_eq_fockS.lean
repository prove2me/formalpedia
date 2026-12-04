-- Prove2me | Theorems.hex_b3.hex_3d.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_fockF_eq_fockS
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.fockF_eq_fockS
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T19:59:36.490744+00:00
-- url     : https://prove2.me/theorems/b33d5f9f-3332-560f-aec2-ce041e110a65
-- title:
--   Trace Integrality: fock F eq fock S
-- statement:
--   The Trace Integrality construction uses the fock F eq fock S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PZBasis.lean#L207-L219
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PZBasis.lean#L207-L219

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

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.fockF_eq_fockS {σ : Type} (f g : MvPolynomial σ ℂ) : fockF f g = fockS g f := by sorry
