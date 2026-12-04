-- Prove2me | Theorems.hex_78.hex_f6.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_kronDet_scalar
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.kronDet_scalar
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T19:55:46.187167+00:00
-- url     : https://prove2.me/theorems/78f6dc98-a657-5be6-9313-bc50dc0ecf64
-- title:
--   Trace Integrality: kron Det scalar
-- statement:
--   The Trace Integrality construction uses the kron Det scalar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/KronDetScalar.lean#L50-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/KronDetScalar.lean#L50-L62

import Mathlib
import Definitions.hex_26.hex_72.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PDetAll
import Definitions.hex_ff.hex_ac.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_KronDetScalar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Formalism.L2.Col
variable {ι : Type} [Fintype ι] [DecidableEq ι] {r : ι → ℕ}

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.kronDet_scalar (τ : ι) (t : ℝˣ) :
    kronDet (r := r) (Pi.mulSingle τ (brpSc ℝ t)) = (t : ℝ) ^ ((Fintype.card (∀ τ, Fin (r τ)) : ℕ) : ℤ) := by sorry
