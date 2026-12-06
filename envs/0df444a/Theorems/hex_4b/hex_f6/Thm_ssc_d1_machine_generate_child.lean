-- Prove2me | Theorems.hex_4b.hex_f6.Thm_ssc_d1_machine_generate_child
-- name    : ssc_d1_machine_generate_child
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:21:28.586875+00:00
-- url     : https://prove2.me/theorems/4bf65902-ef39-5d84-892d-ae682027f163
-- title:
--   One-tape generation of an entire group child
-- statement:
--   Starting from the parent directory and the sample parameters, a fixed Turing machine builds all the new vertex records and the ordered child graph in time and space polynomial in its encoded input length.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), computational ingredients of the contraction theorem and its Boolean specialization. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_fd.hex_9c.Def_SscChildGeneration

open Ssc Ssc.D1

theorem ssc_d1_machine_generate_child :
    ∃ (q : ℕ) (M : Machine q) (D : ℕ),0<D ∧
      ∀ {l r e a d k p : ℕ} (S : PacketBirth.Data l r e a d k p)
        (lp : Fin l→List (Fin e)) (rp : Fin r→List (Fin e)) (ld : Fin l→List Bool) (rd : Fin r→List Bool)
        (lr : ∀v,∀j∈lp v,S.L.rowSide j=S.B.leftColors v) (rr : ∀v,∀j∈rp v,S.L.colSide j=S.B.rightColors v),
        packetCopies e a*4096^a*2^a≤3*e →
        let word := (ChildGeneration.request (ChildRows.dir lp rp ld rd) (ChildGeneration.base S)).map Ssc.bit
        ∃steps≤(word.length+2)^D,HaltsUsing M word (fun out=>out=ChildShape.expected S.B lp rp ld rd lr rr (ChildGeneration.labels S))
          steps ((word.length+2)^D) := by sorry
