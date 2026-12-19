-- Prove2me | Theorems.hex_a7.hex_4e.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Calculus_hasDerivAt_signedChordMoment
-- name    : HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Calculus.hasDerivAt_signedChordMoment
-- status  : Proved
-- author  : @savarin
-- created : 2026-12-15T01:35:10.129774+00:00
-- url     : https://prove2.me/theorems/a74e85ac-de71-5a43-bdfd-958c7596d64b
-- title:
--   Derivative of the signed chord moment
-- statement:
--   For arbitrary real v and a and natural k, on z<1 the signed chord moment has derivative -a times the next moment with exponent a-1.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Calculus/ChordMoments.lean; Git blob 6f016087106688138503e216ffc9ff34e7589089; SHA-256 2086596c816815e0cba1f0b157c31cc9f6a7726e5b02977973d4bdc5de8a9804. Target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Original types and signed integral definition retained under HlawkaDiagonal_v1; only module/public syntax and namespace packaging adapted. No exact existing public signedChordMoment definition was found in the recorded environment search. Private proof-local full-general integral and partial-derivative backports come from Mathlib 31ce06eaadf4a200c0e1407c5f10953cf606b8f8, pinned by this source commit’s lake-manifest.json; the derivative proof closes conversion-generated instance equalities with rfl and normalizes the scalar goal with simp only and ring.

import Definitions.hex_ef.hex_e5.Def_HlawkaDiagonal_v1_ChordMoments

open MeasureTheory Set HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Calculus

theorem HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Calculus.hasDerivAt_signedChordMoment (v a : ℝ) (k : ℕ) {z : ℝ} (hz : z < 1) :
    HasDerivAt (fun u => signedChordMoment v a k u)
      (-a * signedChordMoment v (a - 1) (k + 1) z) z := by sorry
