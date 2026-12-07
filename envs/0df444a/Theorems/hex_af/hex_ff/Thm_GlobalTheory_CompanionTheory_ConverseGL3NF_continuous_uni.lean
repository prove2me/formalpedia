-- Prove2me | Theorems.hex_af.hex_ff.Thm_GlobalTheory_CompanionTheory_ConverseGL3NF_continuous_uni
-- name    : GlobalTheory.CompanionTheory.ConverseGL3NF.continuous_uni
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:06:39.425653+00:00
-- url     : https://prove2.me/theorems/afffd929-6e06-550d-8fe6-b7feff756cef
-- title:
--   Converse GL3 NF: continuous uni
-- statement:
--   The Converse GL3 NF construction uses the continuous uni property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/Gl3ConstantTermUnipotent.lean#L106-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/Gl3ConstantTermUnipotent.lean#L106-L112

import Mathlib
import Definitions.hex_e2.hex_68.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteAdelicGaussians_UpperRightUnipotentInvariance
import Definitions.hex_eb.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Gl3ConstantTermUnipotent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.GA
open GroundTheory.Automorphic.FourierWhittaker
open scoped NumberField.AdeleRing
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConverseGL3NF
variable {K : Type} [Field K] [NumberField K]
local notation "A" => algebraMap K 𝔸[K]

theorem GlobalTheory.CompanionTheory.ConverseGL3NF.continuous_uni {X : Type*} [TopologicalSpace X] {y z : X → 𝔸[K]} (hy : Continuous y)
    (hz : Continuous z) : Continuous fun t => (uni 0 (y t) (z t) : G3K K) := by sorry
