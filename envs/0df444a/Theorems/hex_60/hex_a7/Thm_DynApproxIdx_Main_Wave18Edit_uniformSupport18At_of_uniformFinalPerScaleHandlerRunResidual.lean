-- Prove2me | Theorems.hex_60.hex_a7.Thm_DynApproxIdx_Main_Wave18Edit_uniformSupport18At_of_uniformFinalPerScaleHandlerRunResidual
-- name    : DynApproxIdx.Main.Wave18Edit.uniformSupport18At_of_uniformFinalPerScaleHandlerRunResidual
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-14T14:55:54.313536+00:00
-- url     : https://prove2.me/theorems/60a72fe9-bf6e-55b1-b394-b9ddf5b59fa2
-- title:
--   Closing reduction of Theorem 1.1 at exponent four and $K = \max(C_0,10^{24})$
-- statement:
--   The two run contracts of the fixed-scale word-RAM machine — one for the edit branch and one for the residual-query branch, sharing one program pair, one parse schedule per workload and one persistent image, at clock exponent four and counting constant $K = \max(C_0,10^{24})$ — imply the uniform support interface of Theorem 1.1: there are $c>1$, $e$ and, for every failure exponent $b>0$, a height, a width constant, a program pair and a constant $K$ such that every restricted workload is realized with a stable persistent image, correct operation results and the stated time and space budgets.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, Theorem 1.1 p. 2 (PDF 4), Sections 3.2 and 8-9, Appendix B. The constant is the corrected one from the machine-checked clock audit of the published directory charge.

import Definitions.hex_94.hex_5d.Def_DynApproxIdx_Main_D02Assembly18At

namespace DynApproxIdx.Main.Wave18Edit

open DynBrooks FixedScaleInterface Wave16Edit Wave17Counting

/-- The closing reduction at exponent four and `K = max C₀ 10^24`: the two run
contracts imply the uniform support interface of the fixed-scale machine. -/
theorem uniformSupport18At_of_uniformFinalPerScaleHandlerRunResidual
    (h : UniformFinalPerScaleHandlerRunResidual18At) :
    NativeFixedScaleHandlers.UniformSupport := by sorry

end DynApproxIdx.Main.Wave18Edit
