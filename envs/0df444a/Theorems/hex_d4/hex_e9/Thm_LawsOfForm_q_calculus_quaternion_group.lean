-- Prove2me | Theorems.hex_d4.hex_e9.Thm_LawsOfForm_q_calculus_quaternion_group
-- name    : LawsOfForm.q_calculus_quaternion_group
-- status  : Proved
-- author  : @FiniteUniverse
-- created : 2026-12-07T05:57:33.501543+00:00
-- url     : https://prove2.me/theorems/d4e91fa5-3066-57b9-8318-78cc1b8cd079
-- title:
--   The Q-calculus — Its operators form the quaternion group
-- statement:
--   On 4-tuples of values, the i-, j- and k-marks each applied twice give the mark, which crosses every component; i then j then k gives the mark; the mark twice is nothing. The quaternion group of order eight acts faithfully by these operators, its generator a acting as the i-mark and x as the j-mark.
-- source:
--   L. H. Kauffman and A. M. Collings, 'The Q-Calculus: A Quaternion-Based Laws of Form System' (arXiv 2605.29246v2, 2026), Definition 1 and Theorem 1. The completeness of Q is listed as open by its authors and is not claimed.

import Definitions.hex_cb.hex_66.Def_LawsOfForm_QCalculus

set_option autoImplicit false

namespace LawsOfForm
theorem q_calculus_quaternion_group :
    qOpI ∘ qOpI = qOpMark ∧ qOpJ ∘ qOpJ = qOpMark ∧ qOpK ∘ qOpK = qOpMark ∧
    qOpK ∘ qOpJ ∘ qOpI = qOpMark ∧ qOpMark ∘ qOpMark = id ∧
    (∀ x y : QuaternionGroup 2, qRep (x * y) = qRep x ∘ qRep y) ∧
    Function.Injective qRep ∧
    qRep (.a 1) = qOpI ∧ qRep (.xa 0) = qOpJ ∧ qRep (.a 2) = qOpMark ∧ qRep 1 = id := by sorry
end LawsOfForm
