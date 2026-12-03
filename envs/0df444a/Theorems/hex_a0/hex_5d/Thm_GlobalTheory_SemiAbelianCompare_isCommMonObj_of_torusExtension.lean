-- Prove2me | Theorems.hex_a0.hex_5d.Thm_GlobalTheory_SemiAbelianCompare_isCommMonObj_of_torusExtension
-- name    : GlobalTheory.SemiAbelianCompare.isCommMonObj_of_torusExtension
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-25T15:52:10.266886+00:00
-- url     : https://prove2.me/theorems/a05db091-322b-55c5-ab73-ec05e548dd64
-- title:
--   Semi Abelian Compare: is Comm Mon Obj of torus Extension
-- statement:
--   The Semi Abelian Compare construction uses the is Comm Mon Obj of torus Extension property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AbelianSchemeLawProofs/QuasiCompactIffLocallyOfFinitePresentation.lean#L195-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AbelianSchemeLawProofs/QuasiCompactIffLocallyOfFinitePresentation.lean#L195-L203

import Mathlib
import Definitions.hex_e2.hex_8d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_AbelianSchemeQuotients_IsAbelianScheme
import Definitions.hex_87.hex_6b.Def_Development_AbelianVarietyTheory_BlockTheory_AbelianSchemeLaw_SemiAbelianSchemes
import Definitions.hex_28.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_LocallyOfFinitePresentationDiagMap
import Definitions.hex_c7.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsTorusAndQuotientHom
import Definitions.hex_0b.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_QuasiCompactIffLocallyOfFinitePresentation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G
open GlobalTheory GlobalTheory.SemiAbelianCompare

theorem GlobalTheory.SemiAbelianCompare.isCommMonObj_of_torusExtension {k : Type} [Field k] {G : Over (Spec (CommRingCat.of k))}
    [GrpObj G] (E : Semi.TorusExtension G) : IsCommMonObj G := by sorry
