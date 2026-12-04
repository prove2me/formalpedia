-- Prove2me | Theorems.hex_d8.hex_1e.Thm_DynStrings_Supplement_fusion_projection_repair
-- name    : DynStrings.Supplement.fusion_projection_repair
-- status  : Proved
-- author  : @ajhconway
-- created : 2026-12-04T00:39:16.955752+00:00
-- url     : https://prove2.me/theorems/d81ea62d-f91b-5844-afe6-eff621223c48
-- title:
--   Repair a fusion projection block in at most 92 Word-RAM instructions
-- statement:
--   The Word-RAM prepares a new significance bit, temporarily zeroes the selected block multiplier, packs the remaining blocks and builds its collision-test candidates in parallel. Under the stated word-capacity hypotheses, it halts within 92 instructions with a valid replacement shift word and mask for the retained positions. It preserves all other block shifts, the heap, allocator and coin cursor.
-- source:
--   Pătraşcu and Thorup, Dynamic Integer Sets with Optimal Rank, Select, and Predecessor Search, Sections 2 and 3. https://arxiv.org/abs/1408.3045. Dictionary toolkit of Optimal Dynamic Strings in Compressed Space, Appendix A.2.

import Definitions.hex_c7.hex_42.Def_DynStrings_Supplement_FusionRepair

open DynStrings.Supplement DynStrings.Supplement.FusionFields

theorem DynStrings.Supplement.fusion_projection_repair {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (m : Mem w) (L : ProjectionLayout) (p width k : ℕ)
    (h : L.Valid w) (hp : p / L.blockWidth < 2 * L.pairs) (hk : 2 ≤ k)
    (hread : ProjectionRepairReady m L p width (k ^ 2 / 2))
    (hw : width ≤ w) (hfit : width * (k ^ 2 / 2) ≤ w)
    (hsize : L.bitOffset ≤ width - 1) (hmax : k ^ 2 / 2 ≤ L.maxShift + 1)
    (hcard : (bitSupport (L.mask ||| 2 ^ p)).card ≤ k) :
    let W := BitVec.ofNat w
    let out := run junk repairProjection ω ⟨0, m, .running⟩ 92
    out.status = .halted ∧ out.mem.heap = m.heap ∧ out.mem.next = m.next ∧ out.mem.coin = m.coin ∧
      ∃ s < k ^ 2 / 2, (L.reset p s).Valid w ∧
        out.mem.regs 0 = .word (W (projectionShiftWord (L.reset p s))) ∧
        out.mem.regs 16 = .word (W (L.reset p s).mask) ∧ out.mem.regs 19 = .word (W s) := by
  sorry
