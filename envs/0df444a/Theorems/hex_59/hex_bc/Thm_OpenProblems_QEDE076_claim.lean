-- Prove2me | Theorems.hex_59.hex_bc.Thm_OpenProblems_QEDE076_claim
-- name    : OpenProblems.QEDE076.claim
-- status  : Open
-- author  : @floration
-- created : 2026-11-28T10:53:36.927394+00:00
-- url     : https://prove2.me/theorems/59bc203f-67e4-41f4-adc8-5e162da74977
-- title:
--   Blank jigsaw with few edge shapes
-- statement:
--   An $n\times n$ jigsaw with $k$ edge types is a map assigning to each internal edge of the $n\times n$ grid a type in $[k]$ and an orientation (which side carries the tab); border edges are flat. Its pieces are the $n^2$ unit squares, each regarded as a distinct physical object carrying its four (type, tab/blank) labels up to rotation. An assembly is a placement of all pieces bijectively on the cells, each rotated by a multiple of $90^\circ$, so that every internal edge joins a tab and a blank of the same type and all flat edges lie on the border. Let $k(n)$ be the least $k$ for which some $n\times n$ jigsaw with $k$ edge types has exactly one assembly up to the four rotations of the whole square. Determine the order of $k(n)$; in particular, is $k(n)=\Theta(\sqrt n)$?
-- source:
--   QED open problem QED-E076, https://floration.github.io/QED/#QED-E076

import Mathlib
import Definitions.hex_10.hex_f2.Def_QED_E076

namespace OpenProblems.QEDE076
theorem claim : Claim := by sorry
end OpenProblems.QEDE076
