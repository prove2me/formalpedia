-- Prove2me | Theorems.hex_c2.hex_03.Thm_DynApproxIdx_Main_static_errata_root_direct
-- name    : DynApproxIdx.Main.static_errata_root_direct
-- status  : Proved
-- author  : @pcharalampo
-- created : 2026-12-18T10:57:31.290523+00:00
-- url     : https://prove2.me/theorems/c2039d96-1016-5c0a-aac7-3db86fa7f0fe
-- title:
--   Root direct answers from actual oracle handles
-- statement:
--   Prove that the heavy reference is a prefix of a dictionary word and that the fixed 45-instruction root segment computes and emits the direct intervals from the two handles, reference length and serialized rank structure in at most nine times the logarithmic depth plus 32 ticks. The segment initializes its constants and computes the LCP. Recursive correction branches remain open.
-- source:
--   P. Charalampopoulos, J. Ellert and J. Radoszewski, Dynamic Approximate Text Indexing, manuscript Section 7, Fact fct:kerrata_props and Remark static_improvement (s7_dynamic_errata.tex, lines 50–69 and 216–228). Auxiliary construction for the private index service, https://prove2.me/theorems/02c2f1bc-3c29-5fd7-a878-a7caa18ef24b.

import Definitions.hex_ec.hex_8d.Def_DynApproxIdx_Main_StaticRootOutput
open DynApproxIdx.Main DynApproxIdx.Main.StaticErrataOracleIndex
open DynApproxIdx.Main.WeightedGroups DynApproxIdx.Main.StaticRank
open DynApproxIdx.Main.StaticErrataOracleIndex.Native
open DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM
open DynApproxIdx.Main.ErrataBuckets DynApproxIdx.Main.ErrataDivergence
open DynApproxIdx.Main.StaticErrataOracleIndex.S2
open DynBrooks (Config)

theorem DynApproxIdx.Main.static_errata_root_direct :
  (∀ (before after : OracleProgram) (exit : ℕ),
    placed (before ++ rootCode before.length exit ++ after)
      before.length (rootCode before.length exit)) ∧
  (∀ (corpus : Corpus) (db : Dictionary),
    let xs := entries corpus db
    ∃ h, (db = [] ∧ h = 0 ∨ ∃ i, (i,h) ∈ db) ∧
      (wordAt corpus h).take (Fast.ref xs).length = Fast.ref xs) ∧
  (∀ (P : OracleProgram) (corpus : Corpus) (b exit : ℕ),
    placed P b (rootCode b exit) →
    ∀ (db : List Entry) (pat : Word) (off w p : ℕ) (x : Config w),
    1 ≤ w → 128 ≤ p → p + (10*db.length+5) ≤ 2^w →
    off + db.length < 2^(w-1) → pat.length < 2^(w-1) → (Fast.ref db).length < 2^(w-1) →
    x.pc = b → (x.mem 1).toNat = p → (x.mem 12).toNat = off+db.length →
    wordAt corpus (x.mem 13).toNat = pat →
    (wordAt corpus (x.mem 14).toNat).take (Fast.ref db).length = Fast.ref db →
    (x.mem 15).toNat = (Fast.ref db).length →
    Tape x.mem p (tapeOf w p off (weights (Fast.groups db))) →
    ∃ y, Sends P corpus rootKeep x y (9*Fast.depth db.length+32)
      (encode (shiftBy off (Fast.primary db pat))) ∧ y.pc = exit) := by sorry
