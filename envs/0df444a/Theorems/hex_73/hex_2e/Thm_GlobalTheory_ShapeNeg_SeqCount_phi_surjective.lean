-- Prove2me | Theorems.hex_73.hex_2e.Thm_GlobalTheory_ShapeNeg_SeqCount_phi_surjective
-- name    : GlobalTheory.ShapeNeg.SeqCount.phi_surjective
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:09:44.879423+00:00
-- url     : https://prove2.me/theorems/732e9567-0708-478c-b812-2d5545fbb2e7
-- title:
--   Seq Count: phi surjective
-- statement:
--   The Seq Count construction uses the phi surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CardH1LevelRepFormula.lean#L71-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CardH1LevelRepFormula.lean#L71-L106

import Mathlib
import Definitions.hex_a9.hex_69.Def_Formalism_CharacterColumnKernels_StatementRho
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_03.hex_df.Def_Formalism_WachLatticeTwists_CharacterSplitJumps_Statement
import Definitions.hex_54.hex_2b.Def_ReciprocityTheory_Hypotheses_GalCohDefs
import Definitions.hex_ed.hex_ca.Def_ReciprocityTheory_ReductiveGroups_TraceFormulas_LatDefs
import Definitions.hex_b0.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LevRepZApply
import Definitions.hex_82.hex_75.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardH1LevelRepFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.Gal
noncomputable section
open GlobalTheory GlobalTheory.ShapeNeg GlobalTheory.ShapeNeg.SeqCount
open Formalism.NG ReciprocityTheory.ChartRestriction.T2
variable {O : Type} [CommRing O] {G : Type} [Group G] [TopologicalSpace G]
  {M : Type} [AddCommGroup M] [Module O M]

theorem GlobalTheory.ShapeNeg.SeqCount.phi_surjective (ρ : Representation O G M) (c : O) (hdiv : ∀ m : M, ∃ m' : M, c • m' = m)
    (hlc : ∀ m : M, IsLocallyConstant (fun g => ρ g m)) : Function.Surjective (phi ρ c) := by sorry
