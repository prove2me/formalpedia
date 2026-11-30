-- Prove2me | Theorems.hex_7a.hex_64.Thm_ReciprocityTheory_GeometryOfNumbersTheory_HermFam_nrm_smul_up
-- name    : ReciprocityTheory.GeometryOfNumbersTheory.HermFam.nrm_smul_up
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T06:09:32.114672+00:00
-- url     : https://prove2.me/theorems/7a64edb5-bbe3-4b01-9bd5-fbc1e5864141
-- title:
--   Herm Fam: nrm smul up
-- statement:
--   The Herm Fam construction uses the nrm smul up property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/GeometryOfNumbers/LatticeCovolumes/CountUpSt.lean#L17-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/GeometryOfNumbers/LatticeCovolumes/CountUpSt.lean#L17-L24

import Definitions.hex_9a.hex_40.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_CountSt
import Mathlib
import Definitions.hex_16.hex_16.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_CountUpSt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.GeometryOfNumbersTheory
open NumberField Module MeasureTheory
open scoped ComplexOrder
variable {K : Type*} [Field K] [NumberField K] {V : Type*} [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]

theorem ReciprocityTheory.GeometryOfNumbersTheory.HermFam.nrm_smul_up (h : HermFam K V) (σ : K →+* ℂ) (c : K) (x : V) :
    h.nrm σ (c • x) = ‖σ c‖ * h.nrm σ x := by sorry
