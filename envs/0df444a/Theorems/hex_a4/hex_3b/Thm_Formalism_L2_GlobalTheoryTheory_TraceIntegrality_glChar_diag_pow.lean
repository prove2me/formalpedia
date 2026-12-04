-- Prove2me | Theorems.hex_a4.hex_3b.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_glChar_diag_pow
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.glChar_diag_pow
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T17:53:39.440734+00:00
-- url     : https://prove2.me/theorems/a43bbe28-23f9-5b29-87c5-3286571e34e4
-- title:
--   Trace Integrality: gl Char diag pow
-- statement:
--   The Trace Integrality construction uses the gl Char diag pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PDetAll.lean#L70-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PDetAll.lean#L70-L93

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
variable (K : Type) [Field K] [CharZero K] {n : ℕ} (χ : GL (Fin n) K →* K)

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.glChar_diag_pow (N : ℤ) (hs : ∀ t : Kˣ, χ (brpSc K t) = (t : K) ^ N) (d : Fin n → Kˣ) :
    χ (brpDiag K d) ^ n = (∏ a, (d a : K)) ^ N := by sorry
