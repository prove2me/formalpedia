-- Prove2me | Theorems.hex_ba.hex_99.Thm_GlobalTheory_SumScalarVanishing_exists_expansion
-- name    : GlobalTheory.SumScalarVanishing.exists_expansion
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:40:04.752888+00:00
-- url     : https://prove2.me/theorems/ba999a9b-1e3b-5d8c-87a3-758527285cb9
-- title:
--   Sum Scalar Vanishing: exists expansion
-- statement:
--   The Sum Scalar Vanishing construction uses the exists expansion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsRootCharpolyOfIsRootMinpoly.lean#L99-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsRootCharpolyOfIsRootMinpoly.lean#L99-L121

import Mathlib
import Definitions.hex_64.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRootCharpolyOfIsRootMinpoly
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory GlobalTheory.SumScalarVanishing
variable {F C E : Type} [Field F] [Ring C] [Algebra F C] [Field E] [Algebra F E]

theorem GlobalTheory.SumScalarVanishing.exists_expansion {ι : Type} (b : Module.Basis ι F E) (p : E[X]) :
    ∃ q : ι →₀ F[X], p = q.sum (fun k r => b k • r.map (algebraMap F E)) := by sorry
