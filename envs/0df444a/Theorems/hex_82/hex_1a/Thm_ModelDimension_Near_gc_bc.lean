-- Prove2me | Theorems.hex_82.hex_1a.Thm_ModelDimension_Near_gc_bc
-- name    : ModelDimension.Near.gc_bc
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T01:52:43.2205+00:00
-- url     : https://prove2.me/theorems/821a4656-8a32-4df9-b5e1-c2ed95334203
-- title:
--   Near: gc bc
-- statement:
--   The Near construction uses the gc bc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CommonZeroEvaluation/CombComb.lean#L107-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CommonZeroEvaluation/CombComb.lean#L107-L120

import Mathlib
import Definitions.hex_9c.hex_41.Def_Formalism_LocalToGlobal_ProjectiveLattices_VAtVNeBot
import Definitions.hex_af.hex_e7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_LiePush
import Definitions.hex_00.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_OneArc
import Definitions.hex_09.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_LieCombBaseChange
import Definitions.hex_46.hex_99.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_IsEigenvectorIffLieBasisCoordinates
import Definitions.hex_ec.hex_46.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_CombComb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ModelDimension ModelDimension.Near
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Chart (dualMapR)
open scoped CategoryTheory.Obj
variable {X X' : Scheme.{0}} {R R' : Type} [CommRing R] [CommRing R']
variable {G : Over X} [GrpObj G] {G' : Over X'} [GrpObj G'] {f : X' ⟶ X} {φ : G'.left ⟶ G.left}

theorem ModelDimension.Near.gc_bc (ψ : R →+* R') {x : Sp R ⟶ X} {m : ℕ} {v : Fin m → (Sp (DualNumber R) ⟶ G.left)}
    {cf : Fin m → R} {w : Sp (DualNumber R) ⟶ G.left} (hw : GC G x v cf w) :
    GC G (spMap ψ ≫ x) (fun i => spMap (dualMapR ψ) ≫ v i) (fun i => ψ (cf i)) (spMap (dualMapR ψ) ≫ w) := by sorry
