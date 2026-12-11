-- Prove2me | Theorems.hex_d2.hex_4e.Thm_ConantFreitagMubayiTerry2026_embedding_strong
-- name    : ConantFreitagMubayiTerry2026.embedding_strong
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:32:10.85676+00:00
-- url     : https://prove2.me/theorems/d24e7cf9-3906-5632-9db6-3ef2149b3af0
-- title:
--   Remark 2.3: embeddings of planes with joins are strong
-- statement:
--   If every line of (P, L) is nonempty and every two distinct points of P lie on a line, then every embedding of (P, L) into a partial plane is strong.
-- source:
--   G. Conant, J. Freitag, D. Mubayi and C. Terry, A solution to the Erdős-Evans-Welsh problem, arXiv:2612.09330v1 (2026), Section 2.1, Remark rem:strong

import Definitions.hex_30.hex_5e.Def_ConantFreitagMubayiTerry2026_Defs
import Mathlib

namespace ConantFreitagMubayiTerry2026

open scoped BigOperators

theorem embedding_strong {P P' : Type} (L : Set (Set P)) (L' : Set (Set P'))
    (hne : ∀ l ∈ L, l.Nonempty) (hj : HasJoins L) (hL' : IsPartialPlane L')
    (f : P → P') (g : L → L') (he : IsEmbedding L L' f g) :
    IsStrongEmbedding L L' f g := by sorry

end ConantFreitagMubayiTerry2026
