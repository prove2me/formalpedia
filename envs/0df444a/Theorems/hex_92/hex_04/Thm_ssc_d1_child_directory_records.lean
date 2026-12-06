-- Prove2me | Theorems.hex_92.hex_04.Thm_ssc_d1_child_directory_records
-- name    : ssc_d1_child_directory_records
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:22:21.44928+00:00
-- url     : https://prove2.me/theorems/920482a4-9b49-597a-83d0-830363b6468f
-- title:
--   Child directory records preserve the source vertex values
-- statement:
--   Every descriptor in the generated directory gives the ordered child's vertex function, has polynomial bit length and satisfies the leaf evaluator's arity conditions.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), computational ingredients of the contraction theorem and its Boolean specialization. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_71.hex_23.Def_SscBirthDirectory

open Ssc Ssc.D1

theorem ssc_d1_child_directory_records {s prec a d k p : ℕ} {f : Polynomial ℤ} (mon : f.Monic)
    (root G : PortNetwork (integralTower f (k+1))) (S : PacketBirth.Data G.left G.right G.edges a d k p)
    (lr : ∀v,∀j∈G.leftPort v,S.L.rowSide j=S.B.leftColors v)
    (rr : ∀v,∀j∈G.rightPort v,S.L.colSide j=S.B.rightColors v)
    (old : Fin G.left ⊕ Fin G.right → VertexRecord root.left root.right d k)
    (dim : f.natDegree=d+1) (coef : ∀i : Fin (d+1),S.low.get i=(f.coeff i.val:ZMod (2^(p+1))))
    (inj : Function.Injective S.L.place) (edges : G.edges≤root.edges) (tiles : (2^a)^1000≤s)
    (bits : p+1≤prec+64*root.edges*s)
    (valid : ∀i,(old i).write.length≤VertexRecord.bitBudget s root.edges prec d k (root.left+root.right) ∧
      (old i).ValidAt root.arity s (prec+64*root.edges*s) (G.arity i) ∧
      ∀args,(old i).value mon (fun v=>RingCode.bitVector (p:=v) S.modulus) root args=G.entryOf i args) :
    let H := BirthDirectory.graph mon G S lr rr
    let labels := BirthDirectory.childRecord mon G S lr rr old
    ∀i,(labels i).write.length≤VertexRecord.bitBudget s root.edges prec d k (root.left+root.right) ∧
      (labels i).ValidAt root.arity s (prec+64*root.edges*s) (H.arity i) ∧
      ∀args,(labels i).value mon (fun v=>RingCode.bitVector (p:=v) S.modulus) root args=H.entryOf i args := by sorry
