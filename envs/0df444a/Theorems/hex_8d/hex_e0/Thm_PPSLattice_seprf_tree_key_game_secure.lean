-- Prove2me | Theorems.hex_8d.hex_e0.Thm_PPSLattice_seprf_tree_key_game_secure
-- name    : PPSLattice.seprf_tree_key_game_secure
-- status  : Proved
-- author  : @studer
-- created : 2026-12-08T22:02:31.08623+00:00
-- url     : https://prove2.me/theorems/8de0e0f7-9e93-5ec4-8204-08752b9f02a6
-- title:
--   Key-distribution security of the fixed-coin equivocal tree
-- statement:
--   Use a uniform pseudorandom expansion to show that the mission’s adversary has negligible advantage between honest and equivocated keys of the concrete tree and its independent output-coordinate bundle.
-- source:
--   Hemenway, Jafargholi, Ostrovsky, Scafuro, Wichs, Adaptively Secure Garbled Circuits, Appendix B.2, Algorithms 1–8 and Claims 3–9, https://eprint.iacr.org/2015/1250.pdf#page=29. Goyal–Yadugiri, Theorem 4.3, https://prove2.me/theorems/7d3de116-cd05-403c-9216-d8db58da7694.

import Definitions.hex_be.hex_9a.Def_PPSLattice_TwoKeySEPRFConstruction
open QAlgorithms.Complexity PPSLattice
set_option autoImplicit false

theorem PPSLattice.seprf_tree_key_game_secure (g : TwoKeyTree.ExpansionFamily) (hg : PolyTimeComputable (TwoKeyTree.expansionWord g))
    (hp : TwoKeyTree.ExpansionPseudorandom g) :
    ∀ A : RestrictedDec.Adversary, A.Valid → NoisyOWMPC.Negligible fun lam =>
      |((seprfGame (TwoKeyBundle.scheme (TwoKeyTree.family g)) A lam) true).toReal - 1 / 2| := by sorry
