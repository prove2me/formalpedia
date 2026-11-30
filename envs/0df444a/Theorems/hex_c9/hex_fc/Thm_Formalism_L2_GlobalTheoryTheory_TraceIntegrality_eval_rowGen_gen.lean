-- Prove2me | Theorems.hex_c9.hex_fc.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_eval_rowGen_gen
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.eval_rowGen_gen
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T20:02:50.751018+00:00
-- url     : https://prove2.me/theorems/c9fc4fe9-87fe-5d7e-889a-191d7ab7e4a5
-- title:
--   Trace Integrality: eval row Gen gen
-- statement:
--   The Trace Integrality construction uses the eval row Gen gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/ApplyWordMemDualGen.lean#L14-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/ApplyWordMemDualGen.lean#L14-L31

import Definitions.hex_f8.hex_f3.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_ApplyWordMemDual
import Definitions.hex_2f.hex_74.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PNabla
import Definitions.hex_7d.hex_72.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_ApplyWordMemDualGen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open MvPolynomial Formalism.BasicNotions Formalism.GradedWeylDivisibility Formalism.MainNotions.flipTwoThree
open Formalism.REAL (fockF)

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.eval_rowGen_gen (R : Type) [CommRing R] {r n : ℕ} (a b : Fin r) (t : R)
    (f : MvPolynomial (Fin r × Fin n) R) :
    Polynomial.eval (C t) (rowGen R a b f) = rowAct R (elemMat R a b t) f := by sorry
