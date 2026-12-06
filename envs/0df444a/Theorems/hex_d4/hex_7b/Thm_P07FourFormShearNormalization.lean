-- Prove2me | Theorems.hex_d4.hex_7b.Thm_P07FourFormShearNormalization
-- name    : P07FourFormShearNormalization
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-05T16:45:39.902721+00:00
-- url     : https://prove2.me/theorems/d47ba496-5344-5e77-8941-2cce36cea1c5
-- title:
--   Explicit reversible elimination of the three-plus-one block of an eight-variable four-form
-- statement:
--   Let $g$ be a four-form coefficient function over $\mathbb F_2$ on eight variables and let $A=\{0,1,2,3\}$. If $g_A=1$, the specified sequence of sixteen elementary shears produces a coefficient function $g'$ satisfying $g'_A=1$ and $g'_S=0$ for each four-element set $S$ with $|S\cap A|=3$. Reversing the same shears with the coefficients fixed from $g$ recovers $g$.
--
--   This establishes the coefficient-level normalization step. Invariance of the pairing rank and contraction rank is not asserted here, so this result alone does not prove the full P07 rank spectrum.
-- source:
--   P07 rank-spectrum analysis: normal-form reduction underlying research event P07:v3:20261205T103030Z:01; https://gitlab.com/tradecatlabs/vibe-mathing-cn-internal/-/blob/55b857393d824260103951db0b236d1596ca9504/research-archive/math-seats/live/2026-12-05/P07-20261205T103030Z.jsonl

import Definitions.hex_15.hex_9a.Def_P07NormalizationShears

theorem P07FourFormShearNormalization (g : P07FourForm.Normalize.Support → ZMod 2)
    (hA : g P07FourForm.Normalize.A = 1) :
    P07FourForm.Normalize.normalize g P07FourForm.Normalize.A = 1 ∧
    (∀ s : P07FourForm.Normalize.Support,
      s.card = 4 → (s ∩ P07FourForm.Normalize.A).card = 3 →
      P07FourForm.Normalize.normalize g s = 0) ∧
    P07FourForm.Normalize.steps.reverse.foldl
      (fun h p => P07FourForm.Normalize.shear h p.1 p.2
        (g (insert p.2 (P07FourForm.Normalize.A.erase p.1))))
      (P07FourForm.Normalize.normalize g) = g := by sorry
