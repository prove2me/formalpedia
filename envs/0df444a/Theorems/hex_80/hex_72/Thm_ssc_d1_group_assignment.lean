-- Prove2me | Theorems.hex_80.hex_72.Thm_ssc_d1_group_assignment
-- name    : ssc_d1_group_assignment
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:48.044683+00:00
-- url     : https://prove2.me/theorems/8072c0b7-5a0c-5c0b-aa66-6bdca18ddda6
-- title:
--   Encode and decode all port assignments group by group
-- statement:
--   The local row and column bit strings contain exactly the ports assigned to that group. Taking all group codes gives a bijection with all global pairs of Boolean port assignments.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Appendix D.4.6, the child networks and their descriptions. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_c6.hex_f2.Def_SscGroupAssignments

theorem ssc_d1_group_assignment {n r : ℕ} (rows cols : Fin n → Fin r) (x y : Fin n → Bool) :
    (Ssc.D1.packAssignment rows cols).symm (Ssc.D1.packAssignment rows cols (x,y))=(x,y) ∧
    ∀ g, let bits := Ssc.D1.groupBits rows cols g (Ssc.D1.packAssignment rows cols (x,y) g)
         (∀ i, bits.1 i=y (Ssc.D1.groupedPosition rows ⟨g,i⟩)) ∧
         (∀ i, bits.2 i=x (Ssc.D1.groupedPosition cols ⟨g,i⟩)) ∧
         (∀ i, rows (Ssc.D1.groupedPosition rows ⟨g,i⟩)=g) ∧
         (∀ i, cols (Ssc.D1.groupedPosition cols ⟨g,i⟩)=g) := by sorry
