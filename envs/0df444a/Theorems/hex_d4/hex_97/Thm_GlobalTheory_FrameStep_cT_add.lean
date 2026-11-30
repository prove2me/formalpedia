-- Prove2me | Theorems.hex_d4.hex_97.Thm_GlobalTheory_FrameStep_cT_add
-- name    : GlobalTheory.FrameStep.cT_add
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T00:01:08.752189+00:00
-- url     : https://prove2.me/theorems/d4978063-9c6b-427b-8e89-6568530c7bea
-- title:
--   Frame Step: c T add
-- statement:
--   The Frame Step construction uses the c T add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/UnitaryStabilizerAnisotropicVectorEquivComplemen.lean#L18-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/UnitaryStabilizerAnisotropicVectorEquivComplemen.lean#L18-L19

import Mathlib
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_ad.hex_03.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryStabilizerAnisotropicVectorEquivComplemen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx
open scoped TensorProduct NNReal ENNReal
noncomputable section
open GlobalTheory GlobalTheory.FrameStep
open Formalism.UG (cT cT_mul cT_one UJ)
variable {A : Type} [CommRing A] (s : A →+* A) {m n : Type} [Fintype m] [DecidableEq m]
  [Fintype n] [DecidableEq n]

theorem GlobalTheory.FrameStep.cT_add {p q : Type} (U V : Matrix p q A) : cT s (U + V) = cT s U + cT s V := by sorry
