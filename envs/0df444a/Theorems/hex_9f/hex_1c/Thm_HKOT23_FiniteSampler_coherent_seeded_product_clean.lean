-- Prove2me | Theorems.hex_9f.hex_1c.Thm_HKOT23_FiniteSampler_coherent_seeded_product_clean
-- name    : HKOT23.FiniteSampler.coherent_seeded_product_clean
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-09T00:55:33.743687+00:00
-- url     : https://prove2.me/theorems/9f1c2d60-75f0-5406-be0a-a3f1a3ff23d8
-- title:
--   Coherent composition of finite seed-controlled operators
-- statement:
--   A sequence of conditional operators preserving the seed and returning the workspace to zero on every basis seed acts as the seedwise product. The common workspace is clean after the full sequence.
-- source:
--   Finite tomography implementation for Haah et al., https://arxiv.org/abs/2302.14066, Appendix C

import Mathlib
set_option autoImplicit false
open Matrix

open Classical in
theorem HKOT23.FiniteSampler.coherent_seeded_product_clean {S X Z : Type*} [Fintype S] [Fintype X] [Fintype Z]
    (zero : Z) (l : List ((S → Matrix X X ℂ) × Matrix ((S × X) × Z) ((S × X) × Z) ℂ))
    (h : ∀ (T : (S → Matrix X X ℂ) × Matrix ((S × X) × Z) ((S × X) × Z) ℂ),
      T ∈ l → ∀ r r' x y a,
        T.2 ((r',y),a) ((r,x),zero) =
          if r'=r ∧ a=zero then T.1 r y x else 0) :
    ∀ r r' x y a,
      (l.map Prod.snd).reverse.prod ((r',y),a) ((r,x),zero) =
        if r'=r ∧ a=zero then ((l.map fun T : (S → Matrix X X ℂ) × Matrix ((S × X) × Z) ((S × X) × Z) ℂ => T.1 r).reverse.prod) y x else 0 := by sorry
