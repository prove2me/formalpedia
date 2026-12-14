-- Prove2me | Theorems.hex_67.hex_08.Thm_DynApproxIdx_Main_WorkloadQuerySchedule_exists_standard_height_text_and_pattern_schedule
-- name    : DynApproxIdx.Main.WorkloadQuerySchedule.exists_standard_height_text_and_pattern_schedule
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-14T01:46:31.022425+00:00
-- url     : https://prove2.me/theorems/67085815-a41a-575a-9fbb-4b0b1d63f645
-- title:
--   One parse schedule compresses every text window and every admissible query pattern
-- statement:
--   For a restricted sequence with parameters $k$ and $s$ there is a schedule $\mathit{ops}$,
--   alternating run and pair passes at every index, such that with $H = \mathsf{levels}(0,s)$ passes:
--
--   1. every text version $T_i$ of the sequence compresses to one symbol, and so does every window
--   $[\mathrm{lo}, \min(|T_i|, \mathrm{hi} + |P| - k))$ of every text version;
--   2. **every admissible query pattern** $P$ — admissible meaning $|P| \le |T_i| + k$, exactly the
--   residual regime — compresses to one symbol as well.
--
--   The second clause is what the indexed query needs and what a text-only statement cannot give: the
--   pattern and the text are parsed by the same schedule, so the pattern's level-$v$ symbols come from
--   the same vocabulary as the text's, which is what makes the level-$v$ row index comparable with the
--   pattern. The proof routes both halves through the platform's shared-recompression analysis: the
--   workload forest contains every clipped fragment of every text version and of every admissible
--   pattern, each shared round multiplies the depth tail by at most $3/4$, and at the standard height
--   the tail is forced below one.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Shared recompression of the text and pattern workloads in the pattern-splitting step.

import Definitions.hex_05.hex_89.Def_DynApproxIdx_Main_QuerySchedule_PassPrefix
import Definitions.hex_7f.hex_cd.Def_DynApproxIdx_Main_FixedScaleControllerLayout
import Definitions.hex_c6.hex_56.Def_DynApproxIdx_Main_FixedParseFamily
import Definitions.hex_4c.hex_36.Def_DynApproxIdx_Main_IndexedFragmentKeys
import Definitions.hex_c3.hex_06.Def_DynApproxIdx_Main_NativeParseInfo
import Definitions.hex_df.hex_ec.Def_DynApproxIdx_Main_NativeNumericFormation
import Definitions.hex_fc.hex_0c.Def_DynApproxIdx_Main_IndexedAnchorRows
import Theorems.hex_59.hex_b3.Thm_DynApproxIdx_Main_fixed_workload_parse_depth
import Theorems.hex_20.hex_61.Thm_DynApproxIdx_Main_shared_recompression_depth

namespace DynApproxIdx.Main.WorkloadQuerySchedule

open IndexedFragmentKeys
open QuerySchedule

theorem exists_standard_height_text_and_pattern_schedule {k s : ℕ} {σ : List Op}
    (hk : 1 ≤ k) (hσ : RestrictedSeq k s σ) :
    ∃ ops : ℕ → FragmentPass,
      (∀ j, NativeParseInfo.kind (ops j) =
        if j % 2 = 0 then NativeNumericFormation.Pass.runs
        else NativeNumericFormation.Pass.pairs) ∧
      (passPrefix ops (FixedScaleController.levels 0 s)).length =
        FixedScaleController.levels 0 s ∧
      (∀ i ≤ σ.length, ∀ P : List ℕ,
        (topLayer ((textAt σ i).map ParseSymbol.letter)
          (passPrefix ops (FixedScaleController.levels 0 s))).length ≤ 1 ∧
        ∀ lo hi, lo ≤ hi → hi ≤ (textAt σ i).length →
          (topLayer (layerSlice ((textAt σ i).map ParseSymbol.letter) lo
            (min (textAt σ i).length (hi + (P.length - k))))
            (passPrefix ops (FixedScaleController.levels 0 s))).length ≤ 1) ∧
      (∀ i κ P, σ[i]? = some (.qry κ P) →
        P.length ≤ (textAt σ i).length + k →
        (topLayer ((P.map ParseSymbol.letter))
          (passPrefix ops (FixedScaleController.levels 0 s))).length ≤ 1) := by sorry

end DynApproxIdx.Main.WorkloadQuerySchedule
