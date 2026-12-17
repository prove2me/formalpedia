-- Prove2me | Theorems.hex_d3.hex_0f.Thm_GlobalTheory_RelabDR_antisymm_mixed
-- name    : GlobalTheory.RelabDR.antisymm_mixed
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T18:57:36.877554+00:00
-- url     : https://prove2.me/theorems/d30f1f5d-310d-59f9-994b-129040eaa505
-- title:
--   Relab DR: antisymm mixed
-- statement:
--   The Relab DR construction uses the antisymm mixed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RootSubstitutionFibreDiscriminant.lean#L43-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RootSubstitutionFibreDiscriminant.lean#L43-L66

import Mathlib
import Definitions.hex_66.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RootSub
import Definitions.hex_8c.hex_1f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__InterPolyProdSum_e3635b4e67110d13
import Definitions.hex_50.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdIoiSubEqAntisymmMonomial
import Definitions.hex_2b.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RootSubstitutionFibreDiscriminant
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial
open Formalism.BasicNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4O GlobalTheory.ShFam GlobalTheory.ShFam.Pad
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RelabDR

theorem GlobalTheory.RelabDR.antisymm_mixed {ι : Type} [Fintype ι] (m : ι → ℕ) (b : ι → Prop) [DecidablePred b] :
    GlobalTheory.GoodMetric.antisymm (∏ z : GlobalTheory.GoodMetric.Root m,
      if b z.1 then (-X z : MvPolynomial (GlobalTheory.GoodMetric.Root m) ℝ) ^ (m z.1 - 1 - (z.2 : ℕ)) else X z ^ (z.2 : ℕ)) =
      GlobalTheory.GoodMetric.rootDiscr m := by sorry
