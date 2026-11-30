-- Prove2me | Theorems.hex_b7.hex_49.Thm_GlobalTheory_IndefiniteRowSideFullHecke_MonomialNorms_realized_of
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.MonomialNorms.realized_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T00:07:22.921131+00:00
-- url     : https://prove2.me/theorems/b749e085-e5e7-558d-92db-96539a385b0d
-- title:
--   Monomial Norms: realized of
-- statement:
--   The Monomial Norms construction uses the realized of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/JetGauges/MonomialNorms.lean#L281-L285
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/JetGauges/MonomialNorms.lean#L281-L285

import Mathlib
import Definitions.hex_4f.hex_eb.Def_Formalism_LocalToGlobal_ProjectiveLattices_RosatiLatticeNorms_LamObj
import Definitions.hex_75.hex_1b.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_ArcLineFunctions_QbridgeOf
import Definitions.hex_b8.hex_e7.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_ArchimedeanUniqueness_MetricDef
import Definitions.hex_2a.hex_80.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_ArchimedeanUniqueness_Chi0WeightedSum
import Definitions.hex_ec.hex_f5.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_ArcWitnessExistence_DataXOfModel
import Definitions.hex_fe.hex_3f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FundamentalDomainPointBound
import Definitions.hex_70.hex_9b.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_MonomialNorms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.MonomialNorms
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.L2.Pj.QAt Formalism.L2.Pj.abelian₂
open Formalism.MainNotions Formalism.BasicNotions
variable {D : D7}
variable {T : Core D} {j : ℕ}

theorem GlobalTheory.IndefiniteRowSideFullHecke.MonomialNorms.realized_of (h : ExistsMemberSt) (hs : SupportSt) : ExistsMemberOfCuspData := by sorry
