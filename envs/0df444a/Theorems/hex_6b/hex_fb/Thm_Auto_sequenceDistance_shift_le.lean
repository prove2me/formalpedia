-- Prove2me | Theorems.hex_6b.hex_fb.Thm_Auto_sequenceDistance_shift_le
-- name    : Auto.sequenceDistance_shift_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T15:00:24.132932+00:00
-- url     : https://prove2.me/theorems/6bfb2bc0-4ee5-502b-9f13-7e31134705a7
-- title:
--   Auto: sequence Distance shift le
-- statement:
--   **Proposition (Properties of distance of sequences).**
--
--   Let $a,b,c\in {\rm A}$.
--   Then
--
--   (i) If $\operatorname{dist}(a,b)=0$, then $a=b$.
--
--   (ii) $\operatorname{dist}(a,b)=\operatorname{dist}(b,a)$
--
--   (iii) $\operatorname{dist}(a,c)\le \operatorname{dist}(a,b)+\operatorname{dist}(b,c)$
--
--   (iv) If $c(j)=b(j+1)$, then $\operatorname{dist}(a,c)\le \operatorname{dist}(a,b)+1$.
--
--   (v) For all $t>0$, $\operatorname{dist}(t\cdot a,t\cdot b)=\operatorname{dist}(a,b)$
--
--   (vi) For all $h\in\mathbb{Z}$,
--   $\operatorname{dist}(a,2^h a)\le |h|$.
--
--   See also `Auto.sequenceDistance_zero_eq`,
--   `Auto.sequenceDistance_comm`,
--   `Auto.sequenceDistance_triangle`,
--   `Auto.sequenceDistance_smul`,
--   `Auto.sequenceDistance_pow_two_smul_le`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MultiplicativelySpacedMonotoneSequences.lean#L567-L591
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MultiplicativelySpacedMonotoneSequences.lean#L567-L591

module
public import Mathlib
public import Definitions.hex_86.hex_00.Def_LeanNct_Auto_Preliminaries_MultiplicativelySpacedMonotoneSequences
set_option autoImplicit true
@[expose] public section
public section
open Auto
open Set

theorem Auto.sequenceDistance_shift_le {a b c : ℤ → ℝ}
    (ha : SpacedSequence a) (hb : SpacedSequence b)
    (hc : ∀ j : ℤ, c j = b (j + 1)) :
    SequenceDistance a c ≤ SequenceDistance a b + 1 := by sorry
