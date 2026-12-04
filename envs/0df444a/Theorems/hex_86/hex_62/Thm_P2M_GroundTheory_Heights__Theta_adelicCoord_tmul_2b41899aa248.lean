-- Prove2me | Theorems.hex_86.hex_62.Thm_P2M_GroundTheory_Heights__Theta_adelicCoord_tmul_2b41899aa248
-- name    : P2M_GroundTheory_Heights__Theta_adelicCoord_tmul_2b41899aa248
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:01:57.389042+00:00
-- url     : https://prove2.me/theorems/86621148-3571-558b-bb0b-9b590b017c63
-- title:
--   P2 M Ground Theory Heights  Theta adelic Coord tmul 2b41899aa248: P2 M Ground Theory Heights  Theta adelic Coord tmul 2b41899aa248
-- statement:
--   The P2 M Ground Theory Heights  Theta adelic Coord tmul 2b41899aa248 construction uses the P2 M Ground Theory Heights  Theta adelic Coord tmul 2b41899aa248 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/AdelicFourier.lean#L41-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/AdelicFourier.lean#L41-L44

import Mathlib
import Definitions.hex_8a.hex_07.Def_GroundTheory_HeightsAndTheta_Theta_AdelicFourierCoord
import Definitions.hex_de.hex_84.Def_GroundTheory_GlobalFields_TateThesis_GaussianSchwartz
import Definitions.hex_89.hex_18.Def_GroundTheory_HeightsAndTheta_Theta_AdelicFourier
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Theta
open GroundTheory.Global GroundTheory.Automorphic.GJMatrix NumberField NumberField.mixedEmbedding
  IsDedekindDomain MeasureTheory Measure Matrix Module TensorProduct
open scoped NumberField.AdeleRing ENNReal NNReal SchwartzMap Classical nonZeroDivisors
noncomputable section
set_option synthInstance.maxSize 1000
set_option linter.unusedSectionVars false
variable {K : Type*} [Field K] [NumberField K]
variable {X : Type*} [AddCommGroup X] [Module K X] [FiniteDimensional K X]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

theorem P2M_GroundTheory_Heights__Theta_adelicCoord_tmul_2b41899aa248 (b : Basis ι K X) (a : 𝔸[K]) (x : X) :
    adelicCoord b (a ⊗ₜ x) = fun i ↦ algebraMap K 𝔸[K] (b.repr x i) * a := by sorry

alias «GroundTheory».«Heights₂».«Theta».«adelicCoord_tmul» := P2M_GroundTheory_Heights__Theta_adelicCoord_tmul_2b41899aa248
