-- Prove2me | Theorems.hex_a6.hex_69.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_detTwK_single_scalar
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.detTwK_single_scalar
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T17:53:36.594233+00:00
-- url     : https://prove2.me/theorems/a669c5b5-4b34-5876-b4ef-3ec5b1a20259
-- title:
--   Trace Integrality: det Tw K single scalar
-- statement:
--   The Trace Integrality construction uses the det Tw K single scalar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PDetAll.lean#L172-L185
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PDetAll.lean#L172-L185

import Mathlib
import Definitions.hex_45.hex_92.Def_Formalism_LocalToGlobal_Columns_BrpAevalScaleMonomial
import Definitions.hex_26.hex_72.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PDetAll
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col
variable (K : Type) [Field K] {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.detTwK_single_scalar (lam : ι → DomWeight n) (τ : ι) (t : Kˣ) :
    detTwK lam (Pi.mulSingle τ (brpSc K t)) = (t : K) ^ ((n : ℤ) * (lam τ).detShift) := by sorry
