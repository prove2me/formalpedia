-- Prove2me | Theorems.hex_a4.hex_14.Thm_GlobalTheory_TQCompare_isGrpPullback_id_iff
-- name    : GlobalTheory.TQCompare.isGrpPullback_id_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:16:44.599354+00:00
-- url     : https://prove2.me/theorems/a41474f3-5ef7-466f-a102-53feae11cebd
-- title:
--   TQCompare: is Grp Pullback id iff
-- statement:
--   The TQCompare construction uses the is Grp Pullback id iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/QuotSchemeLocalOfQuotSchemeSt.lean#L21-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/QuotSchemeLocalOfQuotSchemeSt.lean#L21-L57

import Mathlib
import Definitions.hex_e9.hex_ee.Def_Development_AbelianVarietyTheory_Statements_LocalTrivialization_LocTrivOfRetraction
import Definitions.hex_d2.hex_4c.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_TorusQuotientTorsionLift
import Definitions.hex_65.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_FlatQuotientIsoOfSameKernel
import Definitions.hex_e1.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_DimSplitPf
import Definitions.hex_46.hex_70.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_QuotSchemeLocalOfQuotSchemeSt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.TQCompare
open GlobalTheory.UU GlobalTheory.IndefiniteRowSideFullHecke.TorusQuotientTorsionLift
variable {S S' : Scheme.{0}} {X : Type} [AddCommGroup X]

theorem GlobalTheory.TQCompare.isGrpPullback_id_iff {B B' : Over S} [GrpObj B] [GrpObj B'] (β : B.left ⟶ B'.left) :
    IsGrpPullback B B' (𝟙 S) β ↔ ∃ e : B ≅ B', IsMonHom e.hom ∧ e.hom.left = β := by sorry
