-- Prove2me | Theorems.hex_54.hex_99.Thm_GlobalTheory_RelabDRVdm_prod_fin_split
-- name    : GlobalTheory.RelabDRVdm.prod_fin_split
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-17T22:45:44.978487+00:00
-- url     : https://prove2.me/theorems/5499b56e-1f81-579f-8edf-393287634ecb
-- title:
--   Relab DRVdm: prod fin split
-- statement:
--   The Relab DRVdm construction uses the prod fin split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RootSubstitutionVandermondeClass.lean#L17-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RootSubstitutionVandermondeClass.lean#L17-L29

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

theorem GlobalTheory.RelabDRVdm.prod_fin_split (N j : ℕ) (h : j ≤ N) :
    ∏ i : Fin N, (if (i : ℕ) < j then (i : ℕ) + 1 else N - i) = j.factorial * (N - j).factorial := by sorry
