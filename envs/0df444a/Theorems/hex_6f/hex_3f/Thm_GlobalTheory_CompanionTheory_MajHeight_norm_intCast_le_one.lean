-- Prove2me | Theorems.hex_6f.hex_3f.Thm_GlobalTheory_CompanionTheory_MajHeight_norm_intCast_le_one
-- name    : GlobalTheory.CompanionTheory.MajHeight.norm_intCast_le_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:03:24.899605+00:00
-- url     : https://prove2.me/theorems/6f3fe0b3-37b0-5dce-9f56-fd38de10c50a
-- title:
--   Maj Height: norm int Cast le one
-- statement:
--   The Maj Height construction uses the norm int Cast le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AdelicNormRatVectorBound.lean#L35-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AdelicNormRatVectorBound.lean#L35-L42

import Mathlib
import Definitions.hex_29.hex_53.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_AdelicGaussians_UpperRightUnipotentInvariance
import Definitions.hex_ba.hex_80.Def_GroundTheory_AutomorphicForms_ReductionFinite
import Definitions.hex_68.hex_ce.Def_GroundTheory_AutomorphicForms_ReductionMahler
import Definitions.hex_75.hex_0d.Def_GroundTheory_AutomorphicForms_ReductionSiegel
import Definitions.hex_f9.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdelicNormRatVectorBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.GA
open scoped NumberField.AdeleRing
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MajHeight

theorem GlobalTheory.CompanionTheory.MajHeight.norm_intCast_le_one (v : HeightOneSpectrum (𝓞 ℚ)) (k : ℤ) :
    ‖Reduction.finComp v (Reduction.ratVec (fun _ : Fin 1 => (k : ℚ))) 0‖ ≤ 1 := by sorry
