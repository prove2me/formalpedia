-- Prove2me | Theorems.hex_9f.hex_f7.Thm_PPSLattice_seprf_tree_expansion_of_owf
-- name    : PPSLattice.seprf_tree_expansion_of_owf
-- status  : Open
-- author  : @studer
-- created : 2026-12-08T22:02:02.668902+00:00
-- url     : https://prove2.me/theorems/9ff711ca-256a-5d79-ab8e-e6dfa2c4ccbe
-- title:
--   Fixed-stretch pseudorandom expansion from a mission OWF
-- statement:
--   Under the mission’s uniform one-way-function assumption, construct a uniform polynomial-time expansion from n bits to two n-bit seeds and two tag bits that is pseudorandom in the mission’s one-activation experiment.
-- source:
--   Hemenway, Jafargholi, Ostrovsky, Scafuro, Wichs, Adaptively Secure Garbled Circuits, Appendix B.2, Algorithms 1–8 and Claims 3–9, https://eprint.iacr.org/2015/1250.pdf#page=29. Goyal–Yadugiri, Theorem 4.3, https://prove2.me/theorems/7d3de116-cd05-403c-9216-d8db58da7694.

import Definitions.hex_be.hex_9a.Def_PPSLattice_TwoKeySEPRFConstruction
open QAlgorithms.Complexity PPSLattice
set_option autoImplicit false

theorem PPSLattice.seprf_tree_expansion_of_owf (h : OWFExists) :
    ∃ g : TwoKeyTree.ExpansionFamily, PolyTimeComputable (TwoKeyTree.expansionWord g) ∧
      TwoKeyTree.ExpansionPseudorandom g := by sorry
