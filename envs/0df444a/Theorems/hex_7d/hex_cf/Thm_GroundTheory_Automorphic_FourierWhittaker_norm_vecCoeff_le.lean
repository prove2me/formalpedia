-- Prove2me | Theorems.hex_7d.hex_cf.Thm_GroundTheory_Automorphic_FourierWhittaker_norm_vecCoeff_le
-- name    : GroundTheory.Automorphic.FourierWhittaker.norm_vecCoeff_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T22:08:15.510138+00:00
-- url     : https://prove2.me/theorems/7dcf37a5-dafb-4055-b971-2c72955ceff9
-- title:
--   Fourier Whittaker: norm vec Coeff le
-- statement:
--   The Fourier Whittaker construction uses the norm vec Coeff le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/Series.lean#L105-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/Series.lean#L105-L111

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

theorem GroundTheory.Automorphic.FourierWhittaker.norm_vecCoeff_le {f : (ι → 𝔸[K]) → ℂ} {C : ℝ} (hC : ∀ x ∈ vecDomain K ι, ‖f x‖ ≤ C)
    (ξ : ι → K) : ‖vecCoeff f ξ‖ ≤ C := by sorry
