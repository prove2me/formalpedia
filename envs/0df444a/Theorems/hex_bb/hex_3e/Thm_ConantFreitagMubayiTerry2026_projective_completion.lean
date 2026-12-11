-- Prove2me | Theorems.hex_bb.hex_3e.Thm_ConantFreitagMubayiTerry2026_projective_completion
-- name    : ConantFreitagMubayiTerry2026.projective_completion
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:32:00.682269+00:00
-- url     : https://prove2.me/theorems/bb3eb44f-aa86-5fa0-8e31-84450d99f216
-- title:
--   Remark 2.4: an affine plane strongly embeds in its projective completion
-- statement:
--   Every finite affine plane strongly embeds in a finite projective plane.
-- source:
--   G. Conant, J. Freitag, D. Mubayi and C. Terry, A solution to the Erdős-Evans-Welsh problem, arXiv:2612.09330v1 (2026), Section 2.1, Remark rem:proj

import Definitions.hex_30.hex_5e.Def_ConantFreitagMubayiTerry2026_Defs
import Mathlib

namespace ConantFreitagMubayiTerry2026

open scoped BigOperators

theorem projective_completion {P : Type} [Finite P] (L : Set (Set P)) (hA : IsAffinePlane L) :
    ∃ (P' : Type) (_ : Finite P') (L' : Set (Set P')) (f : P → P') (g : L → L'),
      IsProjectivePlane L' ∧ IsStrongEmbedding L L' f g := by sorry

end ConantFreitagMubayiTerry2026
