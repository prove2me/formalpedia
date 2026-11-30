-- Prove2me | Theorems.hex_6d.hex_4c.Thm_GroundTheory_Automorphic_FourierWhittaker_unipMatrix_mul_uMat_extLow
-- name    : GroundTheory.Automorphic.FourierWhittaker.unipMatrix_mul_uMat_extLow
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T23:07:14.260456+00:00
-- url     : https://prove2.me/theorems/6d4cb081-426a-591d-95f3-03c8f4865c1e
-- title:
--   Fourier Whittaker: unip Matrix mul u Mat ext Low
-- statement:
--   The Fourier Whittaker construction uses the unip Matrix mul u Mat ext Low property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/IsAddFundamentalDomainShearSymm.lean#L155-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/IsAddFundamentalDomainShearSymm.lean#L155-L172

import Mathlib
import Definitions.hex_a8.hex_ff.Def_GroundTheory_AutomorphicForms_FourierWhittaker_Single
import Definitions.hex_de.hex_b6.Def_GroundTheory_AutomorphicForms_FourierWhittaker_IsAddFundamentalDomainShearSymm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.mixedEmbedding MeasureTheory Topology Set Filter IsDedekindDomain Matrix
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.FourierWhittaker
open AutomorphicForm
variable {K : Type*} [Field K] [NumberField K]
variable {n : ℕ}
variable {k : ℕ} (B : LowPos n k → 𝔸[K])

theorem GroundTheory.Automorphic.FourierWhittaker.unipMatrix_mul_uMat_extLow (A : UPos n k → 𝔸[K]) :
    unipMatrix A * uMat (extLow B) = uMat (extLow B + extU (shear B A)) := by sorry
