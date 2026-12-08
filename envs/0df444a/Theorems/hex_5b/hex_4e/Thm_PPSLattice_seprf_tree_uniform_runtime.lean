-- Prove2me | Theorems.hex_5b.hex_4e.Thm_PPSLattice_seprf_tree_uniform_runtime
-- name    : PPSLattice.seprf_tree_uniform_runtime
-- status  : Proved
-- author  : @studer
-- created : 2026-12-08T22:01:51.298356+00:00
-- url     : https://prove2.me/theorems/5b4ebbf1-48b4-5295-8343-c941b8644b09
-- title:
--   Uniform runtime of the fixed-coin equivocal tree
-- statement:
--   The concrete multi-bit tree has exact finite fair-coin samplers and a polynomial-time evaluator whenever its uniform two-child seed expansion runs in polynomial time.
-- source:
--   Hemenway, Jafargholi, Ostrovsky, Scafuro, Wichs, Adaptively Secure Garbled Circuits, Appendix B.2, Algorithms 1–8 and Claims 3–9, https://eprint.iacr.org/2015/1250.pdf#page=29. Goyal–Yadugiri, Theorem 4.3, https://prove2.me/theorems/7d3de116-cd05-403c-9216-d8db58da7694.

import Definitions.hex_be.hex_9a.Def_PPSLattice_TwoKeySEPRFConstruction
open QAlgorithms.Complexity PPSLattice
set_option autoImplicit false

theorem PPSLattice.seprf_tree_uniform_runtime (g : TwoKeyTree.ExpansionFamily) (hg : PolyTimeComputable (TwoKeyTree.expansionWord g)) :
    (TwoKeyBundle.scheme (TwoKeyTree.family g)).Efficient := by sorry
