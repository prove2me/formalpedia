-- Prove2me | Theorems.hex_97.hex_b7.Thm_GlobalTheory_RelabDRVdm_rootDiscr_pairs
-- name    : GlobalTheory.RelabDRVdm.rootDiscr_pairs
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-17T22:41:21.231331+00:00
-- url     : https://prove2.me/theorems/97b7666b-280c-50e8-9b9f-ce1983f61255
-- title:
--   Relab DRVdm: root Discr pairs
-- statement:
--   The Relab DRVdm construction uses the root Discr pairs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RootSubstitutionVandermondeClass.lean#L31-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RootSubstitutionVandermondeClass.lean#L31-L42

import Mathlib
import Definitions.hex_66.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RootSub
import Definitions.hex_8c.hex_1f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__InterPolyProdSum_e3635b4e67110d13
import Definitions.hex_55.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundlePullbackMetricFlagsCompat
import Definitions.hex_68.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RootSubstitutionVandermondeClass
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
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RelabDRVdm
open Classical

theorem GlobalTheory.RelabDRVdm.rootDiscr_pairs {ι : Type} [Fintype ι] (m : ι → ℕ) :
    GlobalTheory.GoodMetric.rootDiscr m = ∏ z : GlobalTheory.GoodMetric.Root m, ∏ z' : GlobalTheory.GoodMetric.Root m,
      (if z'.1 = z.1 ∧ (z'.2 : ℕ) < z.2 then X z - X z' else 1) := by sorry
