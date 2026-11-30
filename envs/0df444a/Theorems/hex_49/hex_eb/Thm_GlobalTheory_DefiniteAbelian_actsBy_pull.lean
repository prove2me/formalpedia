-- Prove2me | Theorems.hex_49.hex_eb.Thm_GlobalTheory_DefiniteAbelian_actsBy_pull
-- name    : GlobalTheory.DefiniteAbelian.actsBy_pull
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T13:28:57.994978+00:00
-- url     : https://prove2.me/theorems/49ebbe60-ef31-57b5-bab3-1174254c42c2
-- title:
--   Definite Abelian: acts By pull
-- statement:
--   The Definite Abelian construction uses the acts By pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/SubsingletonOfScalar.lean#L42-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/SubsingletonOfScalar.lean#L42-L57

import Mathlib
import Definitions.hex_16.hex_65.Def_Formalism_SharpRestriction_AbelianModels_AbelianLocalSystemsExist
import Definitions.hex_3b.hex_b9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsLieBasisBaseChange
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_f2.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_DetCondIffHasMultiplicities
import Definitions.hex_5c.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_LeftEqIffLieVecSmul
import Definitions.hex_c7.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsTorusAndQuotientHom
import Definitions.hex_e7.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HomBaseChangeBijectiveOfLeNilradical
import Definitions.hex_19.hex_53.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsAddEquivOfSplitTorusIso
import Definitions.hex_5f.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SubsingletonOfScalar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DefiniteAbelian
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Chart (dualMapR)
open scoped CategoryTheory.Obj
variable {S S' : Scheme.{0}} {k : Type} [CommRing k]

theorem GlobalTheory.DefiniteAbelian.actsBy_pull {G : Over S} {G' : Over S'} [GrpObj G] [GrpObj G'] {f : S' ⟶ S} {F : G'.left ⟶ G.left}
    (h : IsGrpPullback G' G f F) {φ : G ⟶ G} {φ' : G' ⟶ G'} (hφ : φ'.left ≫ F = F ≫ φ.left)
    (t : Sp k ⟶ S') (c : k) : ActsBy G' φ' t c ↔ ActsBy G φ (t ≫ f) c := by sorry
