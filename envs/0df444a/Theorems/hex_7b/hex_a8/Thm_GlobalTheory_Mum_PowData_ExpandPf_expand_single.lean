-- Prove2me | Theorems.hex_7b.hex_a8.Thm_GlobalTheory_Mum_PowData_ExpandPf_expand_single
-- name    : GlobalTheory.Mum.PowData.ExpandPf.expand_single
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T07:19:39.844291+00:00
-- url     : https://prove2.me/theorems/7ba8dba3-1699-546f-8917-b474e6b05730
-- title:
--   Expand Pf: expand single
-- statement:
--   The Expand Pf construction uses the expand single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsBiextensionExpansionGeneratorOfTauBimult.lean#L250-L282
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsBiextensionExpansionGeneratorOfTauBimult.lean#L250-L282

import Mathlib
import Definitions.hex_ab.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPrimitiveValueOfRingElementPsiRelation
import Definitions.hex_61.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsActIffIsDiagEnd
import Definitions.hex_cc.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorMatch
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_92.hex_93.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUnifOfIsMumfordOf
import Definitions.hex_34.hex_62.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_NonemptyFiniteNormalising
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_46.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBiextensionExpansionGeneratorOfTauBimult
import Theorems.hex_ea.hex_39.Thm_GlobalTheory_SS_Smoothening_Cov_single

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT GlobalTheory.Mum GlobalTheory.Mum.Two GlobalTheory.PolDeg GlobalTheory.CechPic
open GlobalTheory.Mum.PowData
open GlobalTheory GlobalTheory.Mum GlobalTheory.Mum.PowData GlobalTheory.Mum.PowData.ExpandPf
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {K : Type} [Fintype K] {T : Over (Sp R)}
  (x : T ⟶ D.P.A) (y : K → (T ⟶ D.P.A))

theorem GlobalTheory.Mum.PowData.ExpandPf.expand_single [DecidableEq K] (hB : D.TauBimult) (j : K) : Expand D (Pi.single j (1 : ℤ)) x y := by sorry
