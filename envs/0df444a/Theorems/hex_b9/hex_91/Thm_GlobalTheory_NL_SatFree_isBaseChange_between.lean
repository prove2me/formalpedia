-- Prove2me | Theorems.hex_b9.hex_91.Thm_GlobalTheory_NL_SatFree_isBaseChange_between
-- name    : GlobalTheory.NL.SatFree.isBaseChange_between
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T04:21:11.517415+00:00
-- url     : https://prove2.me/theorems/b9912dff-46d9-56c3-9a85-d9f711c4b1c8
-- title:
--   Sat Free: is Base Change between
-- statement:
--   The Sat Free construction uses the is Base Change between property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachSaturationImageFreeAndSpans.lean#L15-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachSaturationImageFreeAndSpans.lean#L15-L57

import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_78.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemSatMOfSmul
import Definitions.hex_fd.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqTopOfSpanImage
import Definitions.hex_cd.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FontaineAndDecompletion
import Definitions.hex_5b.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLatticeFreeOfCrystalline
import Definitions.hex_2f.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachSaturationImageFreeAndSpans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices
noncomputable section
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.SatFree

theorem GlobalTheory.NL.SatFree.isBaseChange_between (A E : Type) [CommRing A] [CommRing E] [Algebra A E]
    [Module.Flat A E] (D₁ D₂ : Type) [AddCommGroup D₁] [AddCommGroup D₂]
    [Module E D₁] [Module E D₂] [Module A D₁] [Module A D₂]
    [IsScalarTower A E D₁] [IsScalarTower A E D₂]
    (q : D₁ →ₗ[E] D₂) (hq : Function.Surjective q) (N₁ : Submodule A D₁) (N₂ : Submodule A D₂)
    (h₁ : IsBaseChange E N₁.subtype) (h₂ : IsBaseChange E N₂.subtype)
    (S : Submodule A D₂) (hS : S ≤ N₂) (hqS : ∀ x ∈ N₁, q x ∈ S) :
    IsBaseChange E S.subtype := by sorry
