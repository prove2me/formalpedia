-- Prove2me | Theorems.hex_7b.hex_2c.Thm_GlobalTheory_NL_XNTransfer_image_map_refl
-- name    : GlobalTheory.NL.XNTransfer.image_map_refl
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T15:12:11.81358+00:00
-- url     : https://prove2.me/theorems/7b2cb20b-bd36-52ff-abfe-cf671cfe5757
-- title:
--   XNTransfer: image map refl
-- statement:
--   The XNTransfer construction uses the image map refl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/XNygaardExtComesFromBaseField.lean#L39-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/XNygaardExtComesFromBaseField.lean#L39-L45

import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_a5.hex_53.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RestrictJumps
import Definitions.hex_34.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SepOfHausdorff
import Definitions.hex_33.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachInclusionXQFrobenius
import Definitions.hex_0b.hex_53.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_XNygaardExtComesFromBaseField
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
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.XNTransfer

theorem GlobalTheory.NL.XNTransfer.image_map_refl {O R M : Type} [CommRing O] [AddCommGroup R] [Module O R] [AddCommGroup M]
    [Module O M] (S : Set (R ⊗[O] M)) :
    (TensorProduct.map (LinearMap.id : R →ₗ[O] R) (LinearEquiv.refl O M).toLinearMap) '' S = S := by sorry
