-- Prove2me | Theorems.hex_89.hex_26.Thm_P2M_GroundTheory_Heights__Heights_SectionQuotientFinite_fg_sectionMod_4a21ed654522
-- name    : P2M_GroundTheory_Heights__Heights_SectionQuotientFinite_fg_sectionMod_4a21ed654522
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:36:39.986817+00:00
-- url     : https://prove2.me/theorems/8926f9d7-776e-5eaf-a21c-869f159c8d1b
-- title:
--   P2 M Ground Theory Heights  Heights Section Quotient Finite fg section Mod 4a21ed654522: P2 M Ground Theory Heights  Heights Section Quotient Finite fg section Mod 4a21ed654522
-- statement:
--   The P2 M Ground Theory Heights  Heights Section Quotient Finite fg section Mod 4a21ed654522 construction uses the P2 M Ground Theory Heights  Heights Section Quotient Finite fg section Mod 4a21ed654522 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PSectionQuotFinite.lean#L69-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PSectionQuotFinite.lean#L69-L80

import Mathlib
import Definitions.hex_9d.hex_3c.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsVertRIndexSteps
import Definitions.hex_e9.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PCurveCharts
import Definitions.hex_69.hex_22.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PVertRIndex
import Definitions.hex_e2.hex_b8.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PSectionIndexNorm
import Definitions.hex_72.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PSectionQuotFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I4 MvPolynomial NumberField IsDedekindDomain
noncomputable section
open GroundTheory.Heights₂.Heights.SectionQuotientFinite
variable {T : Type} [Fintype T] {K' : Type} [Field K'] [NumberField K'] (y : (Σ _ : Unit, T) → K')

theorem P2M_GroundTheory_Heights__Heights_SectionQuotientFinite_fg_sectionMod_4a21ed654522 (hy : IsArithVar (mCoordIdeal y) 1) : AddGroup.FG (sectionMod y) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«SectionQuotientFinite».«fg_sectionMod» := P2M_GroundTheory_Heights__Heights_SectionQuotientFinite_fg_sectionMod_4a21ed654522
