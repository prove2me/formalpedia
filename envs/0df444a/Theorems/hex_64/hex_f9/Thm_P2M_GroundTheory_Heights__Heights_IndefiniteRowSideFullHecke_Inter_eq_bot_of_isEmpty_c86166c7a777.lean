-- Prove2me | Theorems.hex_64.hex_f9.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Inter_eq_bot_of_isEmpty_c86166c7a777
-- name    : P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Inter_eq_bot_of_isEmpty_c86166c7a777
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T09:48:25.509498+00:00
-- url     : https://prove2.me/theorems/64f925fe-f7d1-5b67-9996-afa679065e12
-- title:
--   P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Inter eq bot of is Empty c86166c7a777: P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Inter eq bot of is Empty c8
-- statement:
--   The P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Inter eq bot of is Empty c86166c7a777 construction uses the P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Inter eq bot of is Empty c86166c7a777 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/PResExists.lean#L47-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/PResExists.lean#L47-L55

import Mathlib
import Definitions.hex_21.hex_42.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StResExists
import Definitions.hex_24.hex_16.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_JacMinorC
import Definitions.hex_d3.hex_e3.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_IsMultiHomogIdealIff
import Definitions.hex_77.hex_46.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_SchemeRes
import Definitions.hex_34.hex_e9.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ConeChart
import Definitions.hex_f3.hex_da.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ProjLogResCOfCR
import Definitions.hex_a7.hex_3a.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_IfaceInh
import Definitions.hex_3f.hex_2e.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PResExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter
open MvPolynomial
open GroundTheory.Heights₂.Heights.NumbersDVR (MRing)
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
attribute [local instance] _root_.GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter.isEmpty_sigma

theorem P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Inter_eq_bot_of_isEmpty_c86166c7a777 [IsEmpty K] {P : Ideal (MRing ι ℂ)} (hP : P.IsPrime) : P = ⊥ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«IndefiniteRowSideFullHecke».«Inter».«eq_bot_of_isEmpty» := P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Inter_eq_bot_of_isEmpty_c86166c7a777
