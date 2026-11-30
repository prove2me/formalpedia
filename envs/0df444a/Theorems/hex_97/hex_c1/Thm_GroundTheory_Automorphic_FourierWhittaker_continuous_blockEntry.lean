-- Prove2me | Theorems.hex_97.hex_c1.Thm_GroundTheory_Automorphic_FourierWhittaker_continuous_blockEntry
-- name    : GroundTheory.Automorphic.FourierWhittaker.continuous_blockEntry
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T23:07:14.407137+00:00
-- url     : https://prove2.me/theorems/97c1a411-89ed-5b35-948c-b20eb7e0bcbc
-- title:
--   Fourier Whittaker: continuous block Entry
-- statement:
--   The Fourier Whittaker construction uses the continuous block Entry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/IsAddFundamentalDomainShearSymm.lean#L174-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/IsAddFundamentalDomainShearSymm.lean#L174-L180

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

theorem GroundTheory.Automorphic.FourierWhittaker.continuous_blockEntry :
    Continuous (blockEntry (n := n) (r := k) (R := 𝔸[K])) := by sorry
