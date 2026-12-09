-- Prove2me | Theorems.hex_a6.hex_fa.Thm_DynApproxIdx_Main_native_fifo_source_coin_sites
-- name    : DynApproxIdx.Main.native_fifo_source_coin_sites
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T18:24:09.448819+00:00
-- url     : https://prove2.me/theorems/a6fa841b-e624-5393-8809-77e58d44932d
-- title:
--   Exact physical coin sites and lane labels in the finite native FIFO program
-- statement:
--   Every coin instruction of the assembled FIFO supervisor comes from a coin instruction of the finite source program $R$. Each source coin has exactly one fixed assembly offset in each live, background initialization, or background edit image, for each of the three selected banks and each readiness variant. Every such site writes the dedicated scratch register zero. The chronological lane labeling sends all live-image coins to the live script and every initialization or queued-edit coin to the corresponding background script. This characterization holds for arbitrary finite source code, capacities, input streams, and chronological operation numbers.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4. Exact classification of physical coin sites for the pathwise two-phase replay simulation.

import Definitions.hex_25.hex_9a.Def_DynApproxIdx_Main_NativeReplayTrace

namespace DynApproxIdx.Main
open DynBrooks NativeFIFO

theorem native_fifo_source_coin_sites (linked : LinkedProgramSpec) (R : Program) (cap slice : ℕ) :
    let L:=program R cap slice;let loc:=address R cap slice;
    let label:=fun (mode b : Fin 3)=>if mode=0 then Label.liveImage b else if mode=1 then .initImage b else .jobImage b;
    let site:=fun (mode b : Fin 3) (ready : Bool) (p : ℕ)=>loc (label mode b)+
      (16+(if ready then R.length+1+16*R.length else 0)+R.length+1+16*p+1);
    (∀ pc d,L[pc]?=some (.core (.coin d)) ↔ d=0 ∧ ∃ (mode b : Fin 3) (ready : Bool) (p x : ℕ),
      R[p]?=some (.coin x) ∧ pc=site mode b ready p) ∧
    ∀ (mode b : Fin 3) (ready : Bool) (p x : ℕ),R[p]?=some (.coin x) → ∀ k σ op,
      laneAt R cap slice k σ op (site mode b ready p)=(if mode=0 then (liveScript k σ op).tag else (backgroundScript k σ op).tag) := by sorry

end DynApproxIdx.Main
