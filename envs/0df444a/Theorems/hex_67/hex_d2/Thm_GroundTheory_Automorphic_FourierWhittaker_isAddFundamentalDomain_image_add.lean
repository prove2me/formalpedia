-- Prove2me | Theorems.hex_67.hex_d2.Thm_GroundTheory_Automorphic_FourierWhittaker_isAddFundamentalDomain_image_add
-- name    : GroundTheory.Automorphic.FourierWhittaker.isAddFundamentalDomain_image_add
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T22:02:25.313752+00:00
-- url     : https://prove2.me/theorems/67d2d5d9-b479-503c-8a3d-1b2cdff8befb
-- title:
--   Fourier Whittaker: is Add Fundamental Domain image add
-- statement:
--   The Fourier Whittaker construction uses the is Add Fundamental Domain image add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/Series.lean#L48-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/Series.lean#L48-L69

import Mathlib
import Definitions.hex_60.hex_cd.Def_GroundTheory_AutomorphicForms_FourierWhittaker_IsAddFundamentalDomainImageOfMapVecLattice
import Definitions.hex_1a.hex_7c.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharDual
import Definitions.hex_13.hex_f1.Def_GroundTheory_AutomorphicForms_FourierWhittaker_Series
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Topology Set Filter IsDedekindDomain
open scoped NumberField.AdeleRing FourierTransform
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.FourierWhittaker
variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]

theorem GroundTheory.Automorphic.FourierWhittaker.isAddFundamentalDomain_image_add (a : ι → 𝔸[K]) :
    IsAddFundamentalDomain (vecLattice K ι) ((· + a) '' vecDomain K ι) (vecMeasure K ι) := by sorry
