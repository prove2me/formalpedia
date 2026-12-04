-- Prove2me | Theorems.hex_50.hex_50.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Inter_ringKrullDim_bot_of_isEmpty_a350a27755f3
-- name    : P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Inter_ringKrullDim_bot_of_isEmpty_a350a27755f3
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T09:48:35.297414+00:00
-- url     : https://prove2.me/theorems/50502167-a88c-5313-ae51-cad01ef2247e
-- title:
--   P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Inter ring Krull Dim bot of is Empty a350a27755f3: P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Inter ring Krul
-- statement:
--   The P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Inter ring Krull Dim bot of is Empty a350a27755f3 construction uses the P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Inter ring Krull Dim bot of is Empty a350a27755f3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/PResExists.lean#L57-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/PResExists.lean#L57-L61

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

theorem P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Inter_ringKrullDim_bot_of_isEmpty_a350a27755f3 [IsEmpty K] :
    ringKrullDim (MRing ι ℂ ⧸ (⊥ : Ideal (MRing ι ℂ))) = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«IndefiniteRowSideFullHecke».«Inter».«ringKrullDim_bot_of_isEmpty» := P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Inter_ringKrullDim_bot_of_isEmpty_a350a27755f3
