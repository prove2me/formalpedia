-- Prove2me | Theorems.hex_60.hex_c4.Thm_ssc_tm_decode_residue
-- name    : ssc_tm_decode_residue
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:35.882244+00:00
-- url     : https://prove2.me/theorems/60c4f570-10e2-53f2-9d2d-f07cf8ba16c7
-- title:
--   A six-state Turing machine decodes a Boolean residue in exactly P+4 transitions
-- statement:
--   On any tape holding a separator-terminated word of $P$ bits at the head, the explicit six-state machine writes one Boolean bit indicating whether the word contains a one. It halts after exactly $P+4$ transitions and visits only the $P+2$ cells from the initial head through the cell following the separator.
-- source:
--   T. Koana, S. Kumabe and J. Nederlof, Subexponential-Time Algorithms for k-Set Cover and Hamiltonicity via Containers, revision b9bb2e1, Appendix A, output postprocessing

import Definitions.hex_e6.hex_0f.Def_SscTapes

theorem ssc_tm_decode_residue (T : Turing.Tape Ssc.Symbol) (bits : List Bool)
    (input : Ssc.outputAt (q := 5) ⟨0,T⟩ bits) (p : ℤ) :
    ∃ finish : Turing.Tape Ssc.Symbol,
      Ssc.Segment Ssc.zeroTest p (p + bits.length + 1)
        (⟨0,T⟩, p) (bits.length+4) (⟨5,finish⟩, p + bits.length) ∧
      Ssc.outputAt (q := 5) ⟨5,finish⟩ [bits.any id] ∧
      Turing.TM0.step Ssc.zeroTest ⟨5,finish⟩ = none := by sorry
