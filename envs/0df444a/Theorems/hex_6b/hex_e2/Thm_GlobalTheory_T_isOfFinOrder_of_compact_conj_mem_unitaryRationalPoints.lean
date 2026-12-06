-- Prove2me | Theorems.hex_6b.hex_e2.Thm_GlobalTheory_T_isOfFinOrder_of_compact_conj_mem_unitaryRationalPoints
-- name    : GlobalTheory.T.isOfFinOrder_of_compact_conj_mem_unitaryRationalPoints
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T20:09:11.847932+00:00
-- url     : https://prove2.me/theorems/6be22b35-8a37-5892-8fa9-914c53d6cc1d
-- title:
--   T: is Of Fin Order of compact conj mem unitary Rational Points
-- statement:
--   The T construction uses the is Of Fin Order of compact conj mem unitary Rational Points property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsOfFinOrderOfCompactConjMemUnitaryRationalPointStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsOfFinOrderOfCompactConjMemUnitaryRationalPointStatement.lean#L12-L13

import Mathlib
import Definitions.hex_76.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsOfFinOrderOfCompactConjMemUnitaryRationalPoint
import Definitions.hex_97.hex_fe.Def_Development_AbelianVarietyTheory_Statements_EllipticCurveLevels_ClosedAtLConclusionOfMem
import Definitions.hex_d9.hex_47.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousMapPFin
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_ac.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatVecUOfIsSphericalU
import Definitions.hex_9e.hex_01.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsOfFinOrderOfCompactConjMemUnitaryRationalPointStatement
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.GalCut GlobalTheory.UnitaryBC GlobalTheory.Cong GlobalTheory.DefU GlobalTheory.CuspRep GlobalTheory.PRep
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isOfFinOrder_of_compact_conj_mem_unitaryRationalPoints : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (D : Subgroup (UA E n)), IsCompact (D : Set (UA E n)) → ∀ (g : UA E n), ∀ c ∈ D, g * c * g⁻¹ ∈ ratU E n → IsOfFinOrder c := by sorry
