-- Prove2me | Theorems.hex_59.hex_e2.Thm_DynApproxIdx_Main_Wave14Counting_finalUniformImage_static
-- name    : DynApproxIdx.Main.Wave14Counting.finalUniformImage_static
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-14T08:06:53.855903+00:00
-- url     : https://prove2.me/theorems/59e221a1-bef6-557a-98f8-07a8abdb8b4a
-- title:
--   The assembly image is persistent and its dispatcher bound is exact
-- statement:
--   **Statement.** For a scale $s \ge 1$, a residual parameter $k \ge 1$ and a restricted sequence $\sigma$, and for any parse schedule `ops` whose passes alternate letter passes with LCE passes, the reachable split-ledger image `finalUniformImage` at that workload satisfies two static facts:
--
--   $$\mathrm{PersistentImage}(0,1,k,s,w,\ \mathrm{finalUniformImage}\ w\,k\,s\,\sigma\,\mathrm{ops}),$$
--
--   and for every real space allowance `space` that is at least the workload's exact cell allowance `allocation 0 1 k s σ`,
--   $$\mathrm{DispatchSupport}(0,1,k,s,\sigma,\mathrm{space},\mathrm{finalUniformImage}\ w\,k\,s\,\sigma\,\mathrm{ops}).$$
--
--   **What the two facts say.** Persistence is stability under every counter change that respects the frame, together with the image holding in every initialized configuration. Dispatch support is the space side of an operation: every state carrying the invariant occupies at most `space` cells once the dispatcher's own overhead is charged. Both are about the image alone; neither mentions a handler, and the second deliberately leaves the numerical estimate — that `allocation` fits the concrete `space = K·s·F·L^e` — to the caller, so this statement stays true after the cell-allowance parameter is revised.
--
--   **Role.** These are the two static conjuncts of the closing interface at the image the assembly actually uses — the history-aware ledger, not the weaker earlier one. Every later run statement needs them: a handler can only be attached to an image that is stable and initialized, and the dispatcher's space check has to be discharged somewhere.
--
--   **Scope.** No edit or query `RunHandler`, no reachability of the image along a real execution, and no `UniformSupport` is claimed.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf; persistence and dispatcher space of the fixed-scale image between operations. Definitions DynApproxIdx_Main_ReachableSplitLedgerImage (d4d34fa8-d91b-5e36-9482-fc25228a8e75) and DynApproxIdx_Main_FixedScaleImageInterface (51c622d9-2336-5601-a258-114f962e4512).

import Definitions.hex_d4.hex_d3.Def_DynApproxIdx_Main_ReachableSplitLedgerImage
import Definitions.hex_51.hex_c6.Def_DynApproxIdx_Main_FixedScaleImageInterface

open DynApproxIdx.Main DynBrooks FixedScaleInterface Wave12Counting

namespace DynApproxIdx.Main.Wave14Counting

theorem finalUniformImage_static {w k s : ℕ} {σ : List Op}
    (hk : 1 ≤ k) (hσ : RestrictedSeq k s σ) (ops : ℕ → FragmentPass)
    (hkind : ∀ j, NativeParseInfo.kind (ops j) = if j % 2 = 0 then .runs else .pairs) :
    PersistentImage 0 1 k s w (finalUniformImage w k s σ ops) ∧
      ∀ space : ℝ, ((allocation 0 1 k s σ : ℕ) : ℝ) ≤ space →
        DispatchSupport 0 1 k s σ space (finalUniformImage w k s σ ops) := by
  sorry

end DynApproxIdx.Main.Wave14Counting
