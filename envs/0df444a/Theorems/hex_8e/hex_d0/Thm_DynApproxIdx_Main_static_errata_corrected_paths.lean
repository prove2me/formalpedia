-- Prove2me | Theorems.hex_8e.hex_d0.Thm_DynApproxIdx_Main_static_errata_corrected_paths
-- name    : DynApproxIdx.Main.static_errata_corrected_paths
-- status  : Proved
-- author  : @pcharalampo
-- created : 2026-12-18T10:47:35.432621+00:00
-- url     : https://prove2.me/theorems/8ed09588-2d4e-592e-abeb-180d05590f99
-- title:
--   Corrected static errata rows and path comparison bounds
-- statement:
--   Descriptor splices reproduce the edit and Hamming corrections, including row identifiers and multiplicities. Each row produces at most three alternatives with at most two additional segments apiece. On a common path of length j, the LCE walk uses at most 2j+2 inner iterations for pattern versus row and 4j+2 for row versus row. The same bounds apply to combined LCE and letter probes.
-- source:
--   P. Charalampopoulos, J. Ellert and J. Radoszewski, Dynamic Approximate Text Indexing, manuscript Section 7, Fact fct:kerrata_props and Remark static_improvement (s7_dynamic_errata.tex, lines 50–69 and 216–228). Auxiliary construction for the private index service, https://prove2.me/theorems/02c2f1bc-3c29-5fd7-a878-a7caa18ef24b.

import Definitions.hex_9c.hex_34.Def_DynApproxIdx_Main_StaticDescriptorCorrections
open DynApproxIdx.Main DynApproxIdx.Main.ErrataCosts DynApproxIdx.Main.ErrataDivergence DynApproxIdx.Main.DescLCE

theorem DynApproxIdx.Main.static_errata_corrected_paths :
  (∀ (edit : Bool) (src : ℕ → List ℕ) (R W : Desc), Desc.Valid src R → Desc.Valid src W →
    (dcD edit src R W).map (Desc.word src) =
      StaticErrataOracleIndex.dc edit (Desc.word src R) (Desc.word src W)) ∧
  (∀ (edit : Bool) (src : ℕ → List ℕ) (R P : Desc), Desc.Valid src R → Desc.Valid src P →
    (pcD edit src R P).map (Desc.word src) =
      StaticErrataOracleIndex.pc edit (Desc.word src R) (Desc.word src P)) ∧
  (∀ (edit : Bool) (src : ℕ → List ℕ) (R : Desc), Desc.Valid src R →
    ∀ rows : List (ℕ × Desc), (∀ x ∈ rows, Desc.Valid src x.2) →
      rowWords src (expandD edit src R rows) =
        StaticErrataOracleIndex.expand edit (Desc.word src R) (rowWords src rows)) ∧
  (∀ (edit : Bool) (src : ℕ → List ℕ) (R : Desc) (m : ℕ),
    ∀ rows : List (ℕ × Desc), (∀ x ∈ rows, Desc.Valid src x.2 ∧ x.2.length ≤ m) →
      (expandD edit src R rows).length ≤ 3 * rows.length ∧
      ∀ y ∈ expandD edit src R rows, Desc.Valid src y.2 ∧ y.2.length ≤ m + 2) ∧
  (∀ (edit : Bool) (src : ℕ → List ℕ) (ps : DescLCE.Path),
    (∀ p ∈ ps, Desc.Valid src p.2) → ∀ (hq hr : ℕ) (P W : Desc),
    P ∈ patsAlong (pcD edit src) ps [corpusDesc src hq] →
    W ∈ rowsAlong (dcD edit src) ps [corpusDesc src hr] →
    lceD src P W = lcp (Desc.word src P) (Desc.word src W) ∧
    (walkC src P W).cost.len = 0 ∧
    (walkC src P W).cost.lce + (walkC src P W).cost.letter ≤ 2 * ps.length + 2 ∧
    (walkC src P W).cost.iter ≤ 2 * ps.length + 2 ∧
    (walkC src P W).cost.outer ≤ 2 * patEdits ps + 1) ∧
  (∀ (edit : Bool) (src : ℕ → List ℕ) (ps : DescLCE.Path),
    (∀ p ∈ ps, Desc.Valid src p.2) → ∀ (h₁ h₂ : ℕ) (U V : Desc),
    U ∈ rowsAlong (dcD edit src) ps [corpusDesc src h₁] →
    V ∈ rowsAlong (dcD edit src) ps [corpusDesc src h₂] →
    lceD src U V = lcp (Desc.word src U) (Desc.word src V) ∧
    (walkC src U V).cost.len = 0 ∧
    (walkC src U V).cost.lce + (walkC src U V).cost.letter ≤ 4 * ps.length + 2 ∧
    (walkC src U V).cost.iter ≤ 4 * ps.length + 2 ∧
    (walkC src U V).cost.outer ≤ 2 * ps.length + 1) := by sorry
