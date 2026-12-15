-- Prove2me | Theorems.hex_b6.hex_69.Thm_YangMills_iterate_physical_units
-- name    : YangMills.iterate_physical_units
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T02:02:36.734612+00:00
-- url     : https://prove2.me/theorems/b669249e-8259-528a-b084-d389ab799cd6
-- title:
--   Exact conversion of a discrete contraction to physical units
-- statement:
--   For a positive contraction ratio $r$ and a positive mesh size $a$, define the physical rate $m=(-\log r)/a$. For every natural number $n$,
--
--   $$
--   r^n=\exp\!\left(-\frac{-\log r}{a}(an)\right).
--   $$
--
--   The identity is exact algebra for the real exponential and logarithm. It changes the description of a geometric bound from lattice steps to mesh-scaled time and contains no uniformity assertion as $a$ varies.
-- source:
--   Original user-supplied auxiliary development for the Yang–Mills research program, final research archive dated 2026-12-15, SHA-256 0e4a839d1cb8c0a526403a4a9f090e1eac368666e4e8673ff288343ddcb65a72; work/LeanYangMills/Transfer.lean, declaration YangMills.iterate_physical_units, lines 109–115. This is a scoped auxiliary result, not a statement from Jaffe–Witten and not a claim of the Clay theorem.

import Definitions.hex_fc.hex_fb.Def_YangMillsTransferCore_Defs
open scoped ComplexConjugate BigOperators
open Filter Topology
open YangMills
open YangMills.VacuumTransfer

theorem YangMills.iterate_physical_units {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (n : ℕ) :
    r ^ n = Real.exp (-(gapOfContraction r / a) * (a * n)) := by sorry
