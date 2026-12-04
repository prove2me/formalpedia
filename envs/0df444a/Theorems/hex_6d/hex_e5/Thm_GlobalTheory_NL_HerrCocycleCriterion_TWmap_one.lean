-- Prove2me | Theorems.hex_6d.hex_e5.Thm_GlobalTheory_NL_HerrCocycleCriterion_TWmap_one
-- name    : GlobalTheory.NL.HerrCocycleCriterion.TWmap_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T14:37:16.765368+00:00
-- url     : https://prove2.me/theorems/6de5dac2-1057-5ec5-ba34-1fce9b28a5fb
-- title:
--   Herr Cocycle Criterion: TWmap one
-- statement:
--   The Herr Cocycle Criterion construction uses the TWmap one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HerrCocycleOfWittTensorRelations.lean#L23-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HerrCocycleOfWittTensorRelations.lean#L23-L27

import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_a5.hex_53.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RestrictJumps
import Definitions.hex_bf.hex_10.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HerrCocycleOfWittTensorRelations
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices GlobalTheory.NL.CrystallineBase
noncomputable section
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.HerrCocycleCriterion

theorem GlobalTheory.NL.HerrCocycleCriterion.TWmap_one {G : Type} [Group G] [TopologicalSpace G] {Qp LL O : Type} [Field Qp] [Field LL]
    [Algebra Qp LL] [CommRing O] [Algebra O LL] [TopologicalSpace LL] {R : Type} [CommRing R]
    [Algebra O R] (f : R →ₐ[O] R) (T : LocLat G Qp LL O) (t : ↥T.L.T) :
    TWmap f T ((1 : R) ⊗ₜ[O] t) = (1 : R) ⊗ₜ[O] t := by sorry
