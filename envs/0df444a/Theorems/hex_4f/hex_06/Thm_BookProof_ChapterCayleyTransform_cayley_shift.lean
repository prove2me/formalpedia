-- Prove2me | Theorems.hex_4f.hex_06.Thm_BookProof_ChapterCayleyTransform_cayley_shift
-- name    : BookProof.ChapterCayleyTransform.cayley_shift
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-07T21:37:52.066962+00:00
-- url     : https://prove2.me/theorems/4f06c953-acfb-4b0e-a374-4814904304c6
-- title:
--   `BookProof.ChapterCayleyTransform.cayley_shift` (x : T.domain) : cayley T (T.shift (-1) x) = T.shift 1 x
-- statement:
--   Prove the following Lean 4 theorem from `ChapterCayleyTransform`.
--
--   `BookProof.ChapterCayleyTransform.cayley_shift` (x : T.domain) : cayley T (T.shift (-1) x) = T.shift 1 x
--
--   Formalization note: Lean 4 identifier `BookProof.ChapterCayleyTransform.cayley_shift`.

-- Generated from ChapterCayleyTransform.lean — theorem BookProof.ChapterCayleyTransform.cayley_shift
import Definitions.hex_4e.hex_42.Def_ChapterUnitaryTransport
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Mathlib
import Definitions.hex_da.hex_57.Def_ChapterCayleyTransform
import Definitions.hex_70.hex_62.Def_ChapterStoneResolvent
open BookProof.ChapterCayleyTransform


open scoped InnerProductSpace
open Filter Topology


open BookProof.ChapterUnitaryTransport BookProof.ChapterStoneResolvent

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (T : UnboundedSelfAdjoint H)

theorem BookProof.ChapterCayleyTransform.cayley_shift (x : T.domain) : cayley T (T.shift (-1) x) = T.shift 1 x := by sorry
