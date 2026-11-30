-- Prove2me | Theorems.hex_78.hex_c4.Thm_ProbabilityTheory_vectorRegularitySet_anti
-- name    : ProbabilityTheory.vectorRegularitySet_anti
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T04:13:24.398051+00:00
-- url     : https://prove2.me/theorems/78c4e305-977c-4132-afa7-8c95aa622318
-- title:
--   Probability Theory: vector Regularity Set anti
-- statement:
--   The source theorem `ProbabilityTheory.vectorRegularitySet_anti` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/Quasimartingale/CadlagModificationBanach.lean#L247-L250

import Definitions.hex_01.hex_9c.Def_BrownianMotion_StochasticIntegral_Quasimartingale_CadlagModificationBanach_F001

/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-! # Càdlàg modification of martingales with values in a Banach space

We extend the construction of the càdlàg modification of a real quasimartingale (see the file
`BrownianMotion.StochasticIntegral.Quasimartingale.CadlagModification`) to martingales with values
in a Banach space `E`, which is not assumed to be separable.

## Main definitions

* `rightContModif X`: the right-continuous modification of `X`. It is strongly adapted if
  the filtration is right-continuous.
* `cadlagModif X`: the càdlàg modification of `X`. It is strongly adapted if the filtration
  is right-continuous and complete.

Those two processes are `rightContModifOf R X` and `cadlagModifOf R X` for the regularity family
`R = vectorRegularitySet (regularityTimes ι) X` (see `isRegularityFamily_vectorRegularitySet`).
The properties of the modifications which do not depend on the way the regularity family is built
are proved in the file `CadlagModification`.

## Main statements

* `isCadlag_cadlagModif`: the paths of `cadlagModif X` are càdlàg.
* `Martingale.rightContModif_ae_eq`, `Martingale.cadlagModif_ae_eq`: for a martingale
  `X` with respect to a right-continuous filtration, these processes are modifications of `X`.
* `Martingale.exists_isCadlag_modification`: a martingale with values in a Banach space, with
  respect to a right-continuous and complete filtration, has a modification which is a martingale
  with càdlàg paths.

-/


open MeasureTheory Filter
open scoped ENNReal Topology

section Pathwise

variable {α E : Type*} [NormedAddCommGroup E]

end Pathwise

open ProbabilityTheory

variable {ι Ω E : Type*} [LinearOrder ι] [NormedAddCommGroup E]
  {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ι mΩ} {μ : Measure Ω}
  {X : ι → Ω → E} {T : Set ι}

section TotallyBounded

variable [NormedSpace ℝ E] [CompleteSpace E]

variable [OrderBot ι]

end TotallyBounded

theorem ProbabilityTheory.vectorRegularitySet_anti {d₁ d₂ : ι} (hd : d₁ ≤ d₂) :
    vectorRegularitySet T X d₂ ⊆ vectorRegularitySet T X d₁ := by sorry
