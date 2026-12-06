-- Prove2me | Theorems.hex_9d.hex_c3.Thm_ssc_d1_retained_ports
-- name    : ssc_d1_retained_ports
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:58:11.3624+00:00
-- url     : https://prove2.me/theorems/9dc3c583-b5df-5427-9d10-861c65df50b9
-- title:
--   Ordered incidences of retained vertices
-- statement:
--   Transporting the original ordered ports to the child preserves each retained vertex degree. Across the retained side, every numbered child edge occurs exactly once.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Appendix D, child port invariants. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_57.hex_e5.Def_SscChildNetwork

theorem ssc_d1_retained_ports {K : Type} [Fintype K] [DecidableEq K] {n a r l h : ℕ}
    (L : Ssc.D1.TileLayout K n a r) (lv : Fin l → Fin r) (rv : Fin h → Fin r)
    (lp : Fin l → List (Fin n)) (rp : Fin h → List (Fin n))
    (lr : ∀ v, ∀ e∈lp v, L.rowSide e=lv v) (rr : ∀ v, ∀ e∈rp v, L.colSide e=rv v)
    (lc : ((List.finRange l).flatMap lp).Perm (List.finRange n)) (rc : ((List.finRange h).flatMap rp).Perm (List.finRange n))
    (g : Fin r) :
    let V := Ssc.D1.TileLayout.OldVertices lv rv g
    let ports := L.retainedPorts lv rv lp rp lr rr g
    (((List.finRange (Fintype.card V)).flatMap (fun i => ports ((Fintype.equivFin V).symm i))).Perm (List.finRange (L.edgeCount g))) ∧
    (∀ v : {v : Fin l // lv v=g}, (ports (.inl v)).length=(lp v.val).length) ∧
    (∀ v : {v : Fin h // rv v=g}, (ports (.inr v)).length=(rp v.val).length) := by sorry
