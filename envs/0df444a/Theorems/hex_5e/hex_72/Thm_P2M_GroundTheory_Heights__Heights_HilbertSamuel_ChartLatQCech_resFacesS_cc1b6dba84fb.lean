-- Prove2me | Theorems.hex_5e.hex_72.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartLatQCech_resFacesS_cc1b6dba84fb
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartLatQCech_resFacesS_cc1b6dba84fb
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T10:32:23.367704+00:00
-- url     : https://prove2.me/theorems/5e720de5-4d85-5b93-8ff2-ae128aec6d67
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Lat QCech res Faces S cc1b6dba84fb: P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Lat QCech res Faces S cc1b6dba84fb
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Lat QCech res Faces S cc1b6dba84fb construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Lat QCech res Faces S cc1b6dba84fb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PChartLatQCech.lean#L358-L434
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PChartLatQCech.lean#L358-L434

import Mathlib
import Definitions.hex_b0.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsChartLatQCech
import Definitions.hex_39.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenOnFibres
import Definitions.hex_93.hex_cd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PZeroCocycleSection
import Definitions.hex_cc.hex_e1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PChartLatQCech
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.ChartLatQCech
set_option linter.unusedSectionVars false
open GenOnFibres ZeroCocycleSection
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable [LinearOrder K] [∀ k, LinearOrder (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartLatQCech_resFacesS_cc1b6dba84fb {S : Type} [CommRing S] {M : Type} [AddCommGroup M] [Module (MRingOver S ι) M] (z : KH.CechC S ι M 0)
    (hz : KH.cechD S ι M 0 z = 0) (I : KH.Cell K ι 1) (k0 : K) (i1 i2 : ι k0) (hlt : i1 < i2)
    (hI : I.1 k0 = {i1, i2}) (hrest : ∀ k ≠ k0, (I.1 k).card = 1) (J1 J2 : KH.Cell K ι 0)
    (hJ1 : J1.1 = Function.update I.1 k0 ((I.1 k0).erase i1))
    (hJ2 : J2.1 = Function.update I.1 k0 ((I.1 k0).erase i2)) :
    KH.cellRes S M J1.1 I.1 (z J1) = KH.cellRes S M J2.1 I.1 (z J2) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ChartLatQCech».«resFacesS» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartLatQCech_resFacesS_cc1b6dba84fb
