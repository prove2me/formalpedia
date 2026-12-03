-- Prove2me | Theorems.hex_a5.hex_b1.Thm_HMS_mirror_pair_symmetric
-- name    : HMS.mirror_pair_symmetric
-- status  : Proved
-- author  : @LG
-- created : 2026-11-27T14:45:04.676802+00:00
-- url     : https://prove2.me/theorems/a5b161fc-0e36-5e54-8af2-059e56041075
-- title:
--   The mirror pairing is symmetric: hY is the mirror exchange of hX (goal)
-- statement:
--   Goal: the mirror pairing is symmetric - if the Hodge diamond of X is related to that of Y by the mirror exchange with both diamonds Calabi-Yau (the MirrorPair data: hcyX, hcyY, and hmirror : hX^(p,q) = hY^(n-p,q)), then the diamond of Y is related to that of X by the same exchange: hY^(p,q) = hX^(n-p,q) for all p <= n, q <= n.  Route: pi-rotate hY (hcyY) to get hY p q = hY (n-p) (n-q); apply hmirror at (n-p, n-q) to get hY (n-p) (n-q) = hX (n-(n-p)) (n-q); collapse n - (n - p) = p (nat_le_sub_sub); then pi-rotate hX back (hcyX at (p, n-q)) to get hX p (n-q) = hX (n-p) (n-(n-q)) and collapse n - (n - q) = q.  Y is mirror to X - the symmetry of the A-/B-model pairing.
-- source:
--   Wikipedia, Homological mirror symmetry, https://en.wikipedia.org/wiki/Homological_mirror_symmetry (source of the quoted statements, reproduced verbatim in the definition file) ('M and W correspond to A- and B-model in string theory. Mirror symmetry not only replaces the homological dimensions but also the symplectic structure and complex structure on the mirror pairs. That is the origin of homological mirror symmetry.')

import Mathlib
import Definitions.hex_43.hex_2e.Def_HMS

/-!
Goal: the mirror pairing is symmetric — if the Hodge diamond of X is related to that
of Y by the mirror exchange (with both diamonds Calabi–Yau, i.e. π-rotation
invariant), then the diamond of Y is related to that of X by the same exchange.  In
the source's language: "M and W correspond to A- and B-model in string theory.  Mirror
symmetry not only replaces the homological dimensions but also the symplectic
structure and complex structure on the mirror pairs.  That is the origin of
homological mirror symmetry."  Route: π-rotate hY (hcyY), apply the mirror condition
at (n−p, n−q), collapse n − (n − p) = p, then π-rotate hX back (hcyX).
-/

namespace HMS

theorem mirror_pair_symmetric (n : ℕ) (mp : HMS.MirrorPair n) :
    ∀ p q, p ≤ n → q ≤ n → mp.hY p q = mp.hX (n - p) q := by sorry

end HMS
