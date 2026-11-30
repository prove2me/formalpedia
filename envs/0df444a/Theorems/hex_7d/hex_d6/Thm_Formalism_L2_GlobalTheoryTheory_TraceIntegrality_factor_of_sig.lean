-- Prove2me | Theorems.hex_7d.hex_d6.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_factor_of_sig
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.factor_of_sig
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T16:03:13.705983+00:00
-- url     : https://prove2.me/theorems/7dd61c66-1498-567a-8b60-3867dc5be370
-- title:
--   Trace Integrality: factor of sig
-- statement:
--   The Trace Integrality construction uses the factor of sig property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/CTEqConjTranspose.lean#L43-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/CTEqConjTranspose.lean#L43-L80

import Definitions.hex_32.hex_b7.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PMsShort
import Definitions.hex_32.hex_2c.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_CTEqConjTranspose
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
open Matrix

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.factor_of_sig {n : ℕ} (G : Matrix (Fin n) (Fin n) ℂ) (p q : ℕ) (h : Formalism.UG.HasSignature G p q)
    (hpq : q = 0 ∨ p = 0) :
    ∃ (e : Fin n ≃ Fin p ⊕ Fin q) (Q : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) (s : ℂ),
      ‖s‖ = 1 ∧ G.reindex e e = s • (Qᴴ * Q) := by sorry
