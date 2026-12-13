-- Prove2me | Theorems.hex_64.hex_04.Thm_Kyprianou_Ch02_bvLevyBVCadlagPositiveJumpsSummableV1
-- name    : Kyprianou.Ch02.bvLevyBVCadlagPositiveJumpsSummableV1
-- status  : Proved
-- author  : @pageman
-- created : 2026-11-28T08:43:43.046511+00:00
-- url     : https://prove2.me/theorems/6404a853-5d35-44a8-9dce-4a60185452f0
-- title:
--   BV càdlàg paths have summable positive jumps
-- statement:
--   Let $X\colon\mathbb{R}_{\ge0}\to\mathbb{R}$ be locally of bounded variation on the universe and càdlàg. Then for every horizon $t\ge0$, the family of positive jumps $s\mapsto\max(X_s-X_{s-},0)$ indexed by $s\in(0,t]$ is summable. This is the corrected analytic endpoint replacing unrestricted pointwise monotonicity of jump sums, which fails under Mathlib\texttt{'s} convention that a non-summable real series has sum $0$.
-- source:
--   Kyprianou Ch.2 jump decomposition; Mathlib tsum summability gate

import Mathlib
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch02.bvLevyBVCadlagPositiveJumpsSummableV1
    (X : ℝ≥0 → ℝ)
    (hBV : LocallyBoundedVariationOn X Set.univ)
    (hCad : ProbabilityTheory.IsCadlag X)
    (t : ℝ≥0) :
    Summable fun s : Set.Ioc (0 : ℝ≥0) t =>
      max (X s.1 - Filter.limUnder (nhdsWithin s.1 (Set.Iio s.1)) X) 0 := by sorry
