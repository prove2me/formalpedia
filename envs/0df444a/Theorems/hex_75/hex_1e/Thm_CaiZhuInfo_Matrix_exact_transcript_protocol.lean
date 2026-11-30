-- Prove2me | Theorems.hex_75.hex_1e.Thm_CaiZhuInfo_Matrix_exact_transcript_protocol
-- name    : CaiZhuInfo.Matrix.exact_transcript_protocol
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T01:03:44.659388+00:00
-- url     : https://prove2.me/theorems/751eb182-7b4b-505b-ad54-5f225232a26d
-- title:
--   An exact transcript-determined protocol exists
-- statement:
--   Let $\mathcal X,\mathcal Y,\mathcal Z$ be finite sets with $\mathcal Z$ nonempty and let $f:\mathcal X\times\mathcal Y\to\mathcal Z$. There is a finite interactive protocol whose output is determined by its transcript (public tape and messages) and which computes $f$ with zero error on every input pair:
--   $$\Pr[\hat f(x,y)\ne f(x,y)]=0\qquad\text{for all }x\in\mathcal X,\ y\in\mathcal Y.$$
--
--   For instance, Alice sends a binary encoding of $x$, Bob replies with a binary encoding of $f(x,y)$, and the output is decoded from the message history. The statement shows that the constraint sets in the definitions of information complexity are nonempty, for both output conventions and both error conventions.
-- source:
--   Cai–Zhu, Information Complexity of Inner Product and Matrix Multiplication via Shannon-to-Min-Entropy Conversion, STOC 2027 submission #616, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/616.pdf, §1.1 p.2 (transcript-determined convention) and §6.4 p.24 (Bob sends the computed value): the trivial exact protocol

import Mathlib
import Definitions.hex_30.hex_8e.Def_CaiZhuInfo_Matrix_protocolKernel

open MeasureTheory
open scoped Classical ENNReal

namespace CaiZhuInfo.Matrix

theorem exact_transcript_protocol {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [Nonempty Z] [MeasurableSpace X] [MeasurableSpace Y] (f : X → Y → Z) :
    ∃ P : Protocol X Y Z, P.TranscriptDetermined ∧ ∀ x y, P.pointwiseError f x y = 0 := by sorry

end CaiZhuInfo.Matrix
