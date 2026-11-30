-- Prove2me | Theorems.hex_88.hex_19.Thm_GroundTheory_Automorphic_FourierWhittaker_pair_neg
-- name    : GroundTheory.Automorphic.FourierWhittaker.pair_neg
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T22:02:21.264206+00:00
-- url     : https://prove2.me/theorems/88192e7d-d758-56db-97bd-f6fc41b674ff
-- title:
--   Fourier Whittaker: pair neg
-- statement:
--   The Fourier Whittaker construction uses the pair neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/Series.lean#L21-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/Series.lean#L21-L22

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

theorem GroundTheory.Automorphic.FourierWhittaker.pair_neg (ξ : ι → K) (x : ι → 𝔸[K]) : pair ξ (-x) = -pair ξ x := by sorry
