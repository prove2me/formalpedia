-- Prove2me | Theorems.hex_8d.hex_d3.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ZeroCocycleSection_res_faces_18faa5363342
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ZeroCocycleSection_res_faces_18faa5363342
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:26:43.985138+00:00
-- url     : https://prove2.me/theorems/8dd3d3cd-a6ff-56af-b136-ddb3ba82dd60
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Zero Cocycle Section res faces 18faa5363342: P2 M Ground Theory Heights  Heights Hilbert Samuel Zero Cocycle Section res faces 18faa5363342
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Zero Cocycle Section res faces 18faa5363342 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Zero Cocycle Section res faces 18faa5363342 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PZeroCocycleSection.lean#L267-L343
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PZeroCocycleSection.lean#L267-L343

import Mathlib
import Definitions.hex_70.hex_41.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsZeroCocycleSection
import Definitions.hex_93.hex_cd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PZeroCocycleSection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.ZeroCocycleSection
set_option linter.unusedSectionVars false
open GenOnFibres
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {Ω : Type} [Field Ω] {y : (Σ k, ι k) → Ω}
variable [LinearOrder K] [∀ k, LinearOrder (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ZeroCocycleSection_res_faces_18faa5363342 {M : Type} [AddCommGroup M] [Module (MRing ι) M] (z : KH.CechC ℤ ι M 0)
    (hz : KH.cechD ℤ ι M 0 z = 0) (I : KH.Cell K ι 1) (k0 : K) (i1 i2 : ι k0) (hlt : i1 < i2)
    (hI : I.1 k0 = {i1, i2}) (hrest : ∀ k ≠ k0, (I.1 k).card = 1) (J1 J2 : KH.Cell K ι 0)
    (hJ1 : J1.1 = Function.update I.1 k0 ((I.1 k0).erase i1))
    (hJ2 : J2.1 = Function.update I.1 k0 ((I.1 k0).erase i2)) :
    KH.cellRes ℤ M J1.1 I.1 (z J1) = KH.cellRes ℤ M J2.1 I.1 (z J2) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ZeroCocycleSection».«res_faces» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ZeroCocycleSection_res_faces_18faa5363342
