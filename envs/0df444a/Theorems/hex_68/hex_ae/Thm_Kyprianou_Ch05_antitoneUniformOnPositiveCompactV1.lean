-- Prove2me | Theorems.hex_68.hex_ae.Thm_Kyprianou_Ch05_antitoneUniformOnPositiveCompactV1
-- name    : Kyprianou.Ch05.antitoneUniformOnPositiveCompactV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:49:52.156679+00:00
-- url     : https://prove2.me/theorems/68aedf7b-0815-5f9a-b063-5428988481bf
-- title:
--   Pointwise convergence of antitone functions to a continuous limit is uniform on positive compact sets
-- statement:
--   Pointwise convergence of antitone functions to a continuous limit is uniform on positive compact sets
-- source:
--   Kyprianou (2006), Theorem 5.16

import Mathlib
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch05.antitoneUniformOnPositiveCompactV1 {I : Type} (l : Filter I) (F : I → Real → Real) (g : Real → Real)
    (K : Set Real) (hK : IsCompact K) (hKp : K ⊆ Ioi 0)
    (hg : ContinuousOn g (Ioi 0))
    (hm : ∀ᶠ i in l, AntitoneOn (F i) (Ioi 0))
    (ht : ∀ x : Real, 0 < x → Tendsto (fun i => F i x) l (nhds (g x))) :
    ∀ e : Real, 0 < e → ∀ᶠ i in l, ∀ x ∈ K, |F i x-g x| < e := by sorry
