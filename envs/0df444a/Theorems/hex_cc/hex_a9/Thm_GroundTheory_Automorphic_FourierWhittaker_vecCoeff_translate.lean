-- Prove2me | Theorems.hex_cc.hex_a9.Thm_GroundTheory_Automorphic_FourierWhittaker_vecCoeff_translate
-- name    : GroundTheory.Automorphic.FourierWhittaker.vecCoeff_translate
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T22:02:33.938609+00:00
-- url     : https://prove2.me/theorems/cca957eb-2d07-5cd1-a3ee-320ced7ea6bb
-- title:
--   Fourier Whittaker: vec Coeff translate
-- statement:
--   The Fourier Whittaker construction uses the vec Coeff translate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/Series.lean#L82-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/Series.lean#L82-L103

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

theorem GroundTheory.Automorphic.FourierWhittaker.vecCoeff_translate {f : (ι → 𝔸[K]) → ℂ} (hf : ∀ ξ ∈ vecLattice K ι, ∀ x, f (ξ + x) = f x)
    (a : ι → 𝔸[K]) (ξ : ι → K) :
    vecCoeff (fun x => f (x + a)) ξ = GroundTheory.Global.adelicChar K (pair ξ a) * vecCoeff f ξ := by sorry
