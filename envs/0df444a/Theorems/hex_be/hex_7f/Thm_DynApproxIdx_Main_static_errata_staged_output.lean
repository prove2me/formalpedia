-- Prove2me | Theorems.hex_be.hex_7f.Thm_DynApproxIdx_Main_static_errata_staged_output
-- name    : DynApproxIdx.Main.static_errata_staged_output
-- status  : Proved
-- author  : @pcharalampo
-- created : 2026-12-18T09:32:24.05367+00:00
-- url     : https://prove2.me/theorems/be7f8b43-d9f6-5048-a776-e6faa07b52ef
-- title:
--   From staged intervals to a native static query body
-- statement:
--   Assuming a search stages the concrete endpoints within the stated frame and time bounds, prove the output loop yields the query contract including all intermediate space bounds, exact output and table preservation.
-- source:
--   P. Charalampopoulos, J. Ellert and J. Radoszewski, Dynamic Approximate Text Indexing, manuscript Section 7, Fact fct:kerrata_props and Remark static_improvement (s7_dynamic_errata.tex, lines 50–69 and 216–228). Auxiliary construction for the private index service, https://prove2.me/theorems/02c2f1bc-3c29-5fd7-a878-a7caa18ef24b.

import Definitions.hex_c2.hex_31.Def_DynApproxIdx_Main_StaticIntervalMachine
open DynApproxIdx.Main
open DynApproxIdx.Main.StaticErrataOracleIndex DynApproxIdx.Main.StaticErrataOracleIndex.Native
open DynApproxIdx.Main.StaticErrataOracleIndex.S2 DynApproxIdx.Main.StaticErrataOracleIndex.S2b
open DynApproxIdx.Main.ErrataDivergence (Word)
open DynBrooks (Config)

theorem DynApproxIdx.Main.static_errata_staged_output :
  ∀ {w : ℕ} (r : Word) (P : OracleProgram) (corpus : Corpus)
    (db : Dictionary) (k : ℕ) (edit : Bool) (ready : Config w) (R rg b n : ℕ) (S B : ℝ)
    (hw : 2 ≤ w) (code : s4b_At P b R)
    (hn : usedCells ready ≤ n) (space : (n : ℝ) + 128 ≤ S)
    (table : terminalTable ready = labelsK edit (concreteHooks edit) k (entries corpus db))
    (search : ∀ h < corpus.size, ∀ x : Config w, x.pc = R + 1 → x.input = [] →
      (x.mem rg).toNat = h → (∀ j ≥ 128, x.mem j = ready.mem j) →
      let rs := emitK edit (concreteHooks edit) k (wordAt corpus h) (entries corpus db)
      ∃ t p : ℕ, let y := run P corpus x t
        Silent P corpus x t ∧ (((t + 9 * rs.length + 4 : ℕ) : ℝ) ≤ B) ∧
        (∀ j ≤ t, LeReal (usedCells (run P corpus x j)) S) ∧
        y.pc = b ∧ y.input = [] ∧ y.output = x.output ∧
        (∀ j ≥ 128, y.mem j = ready.mem j) ∧
        (y.mem 1).toNat = p ∧ (y.mem 2).toNat = p + 2 * rs.length ∧
        p + 2 * rs.length < 2 ^ (w - 1) ∧ 8 < p ∧ s4b_ArrayAt y.mem p rs ∧
        (y.mem 7).toNat = 1 ∧ (y.mem 8).toNat = 2),
    BodySpec r P corpus db k edit ready R rg S B := by sorry
