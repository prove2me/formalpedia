-- Prove2me | Theorems.hex_4a.hex_de.Thm_MeasureTheory_Filtration_hasLimitProcess_smul_iff_u2080__p2m_58fc91ca6bf8
-- name    : MeasureTheory.Filtration.hasLimitProcess_smul_iff_u2080__p2m_58fc91ca6bf8
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T02:38:03.517271+00:00
-- url     : https://prove2.me/theorems/4adee004-16ff-4190-bbf6-7f1c97406465
-- title:
--   Measure Theory Filtration: has Limit Process smul iff
-- statement:
--   The source theorem `MeasureTheory.Filtration.hasLimitProcess_smul_iff₀` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/leanprover-community/mathlib4/blob/6135ffb78e8bcd3fcc8ec02f3f82ea0b0737358b/Mathlib/Probability/Process/LimitProcess.lean#L103-L109

import Definitions.hex_ce.hex_1d.Def_BrownianMotion_P2MCompat_Mathlib_Probability_Process_LimitProcess_F001

/-
Copyright (c) 2026 Etienne Marion. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Etienne Marion, Kexing Ying, Rémy Degenne
-/

/-!

# Limit of a stochastic process

Under certain assumptions, classical familes of processes such as martingales converge as time
goes to infinity, and several important properties of the process can be inferred from this limit,
so that it is useful to be able to refer to this limit via a definition.
This file thus provides a definition `𝓕.limitProcess X P`, which is the limit of the process `X`
under the measure `P` with an ambient filtration `𝓕`. This is defined for any `X : ι → Ω → E`,
but of course it only makes sense if `X` converges. Moreover, in concrete use cases, `X` will
be strongly adapted to the filtration `𝓕`, so that the limit will be `⨆ t, 𝓕 t`-strongly measurable.
Therefore we define `𝓕.limitProcess X P` to be a `⨆ t, 𝓕 t`-strongly measurable almost everywhere
limit if it exists, and `0` otherwise.

This definition is for example used to phrase the a.e. martingale convergence theorem
`Submartingale.ae_tendsto_limitProcess` where an L¹-bounded submartingale `X` adapted to `𝓕`
converges to `limitProcess X 𝓕 P` `P`-almost everywhere.

In this file we provide the definition and prove basic preservation properties of the limit
under continuous maps.

Because several properties often rely on the fact that the limit exists, we also define a predicate
`HasLimitProcess X 𝓕 P` which states that `X` does converge `P`-almost surely towards a
`⨆ t, 𝓕 t`-strongly measurable function.

-/

public section

open MeasureTheory Filter
open scoped Topology ENNReal NNReal

open MeasureTheory.Filtration

variable {ι Ω E F G : Type*} [Preorder ι] {mΩ : MeasurableSpace Ω} [TopologicalSpace E]
  [TopologicalSpace F] [TopologicalSpace G] {P : Measure Ω} {𝓕 : Filtration ι mΩ}
  {X Y : ι → Ω → E} {Z : ι → Ω → F} {g : Ω → E}



/-! ### `HasLimitProcess` predicate -/

theorem MeasureTheory.Filtration.hasLimitProcess_smul_iff_u2080__p2m_58fc91ca6bf8 {G : Type*} [GroupWithZero G] [MulAction G E]
    [ContinuousConstSMul G E] {c : G} (hc : c ≠ 0) :
    HasLimitProcess (c • X) 𝓕 P ↔ HasLimitProcess X 𝓕 P := by sorry
