-- Prove2me | Theorems.hex_d3.hex_04.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ZeroCocycleSection_smul_quot_7cd1a7644ca1
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ZeroCocycleSection_smul_quot_7cd1a7644ca1
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T16:50:51.182138+00:00
-- url     : https://prove2.me/theorems/d30474b0-8d85-5eb3-aeb5-4ce33f1f16db
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Zero Cocycle Section smul quot 7cd1a7644ca1: P2 M Ground Theory Heights  Heights Hilbert Samuel Zero Cocycle Section smul quot 7cd1a7644ca1
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Zero Cocycle Section smul quot 7cd1a7644ca1 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Zero Cocycle Section smul quot 7cd1a7644ca1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PZeroCocycleSection.lean#L65-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PZeroCocycleSection.lean#L65-L66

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
variable {S : Type} [CommRing S] {V : Ideal (MRingOver S ι)}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ZeroCocycleSection_smul_quot_7cd1a7644ca1 (r : MRingOver S ι) (a : MRingOver S ι ⧸ V) : r • a = Ideal.Quotient.mk V r * a := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ZeroCocycleSection».«smul_quot» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ZeroCocycleSection_smul_quot_7cd1a7644ca1
