-- Prove2me | Theorems.hex_b9.hex_24.Thm_GroundTheory_Automorphic_FourierWhittaker_continuous_shear_symm
-- name    : GroundTheory.Automorphic.FourierWhittaker.continuous_shear_symm
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T23:07:19.703362+00:00
-- url     : https://prove2.me/theorems/b92486ce-e831-57c9-8de5-1105132ac2f3
-- title:
--   Fourier Whittaker: continuous shear symm
-- statement:
--   The Fourier Whittaker construction uses the continuous shear symm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/IsAddFundamentalDomainShearSymm.lean#L186-L188
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/IsAddFundamentalDomainShearSymm.lean#L186-L188

import Mathlib
import Definitions.hex_a8.hex_ff.Def_GroundTheory_AutomorphicForms_FourierWhittaker_Single
import Definitions.hex_de.hex_b6.Def_GroundTheory_AutomorphicForms_FourierWhittaker_IsAddFundamentalDomainShearSymm
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm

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

theorem GroundTheory.Automorphic.FourierWhittaker.continuous_shear_symm : Continuous (shear B).symm := by sorry
