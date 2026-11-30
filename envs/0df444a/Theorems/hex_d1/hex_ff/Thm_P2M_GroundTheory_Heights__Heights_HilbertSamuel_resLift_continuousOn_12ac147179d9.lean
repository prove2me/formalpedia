-- Prove2me | Theorems.hex_d1.hex_ff.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_resLift_continuousOn_12ac147179d9
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_resLift_continuousOn_12ac147179d9
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T16:04:26.189052+00:00
-- url     : https://prove2.me/theorems/d1ffe45b-2aa8-4909-967c-973876787404
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel res Lift continuous On 12ac147179d9: P2 M Ground Theory Heights  Heights Hilbert Samuel res Lift continuous On 12ac147179d9
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel res Lift continuous On 12ac147179d9 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel res Lift continuous On 12ac147179d9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/ResolutionPotentials.lean#L16-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/ResolutionPotentials.lean#L16-L25

import Mathlib
import Definitions.hex_68.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ResolutionMetricObjects
import Definitions.hex_d3.hex_c6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PotentialContDiffAt
import Definitions.hex_63.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_AMixSt
import Definitions.hex_9c.hex_bd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ResolutionPotentials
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.AnForm.M Filter Topology
open scoped ContDiff
noncomputable section
variable {D : ℕ} {Ω : Type} [Field Ω] [CharZero Ω] {κ : Type} [Fintype κ]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_resLift_continuousOn_12ac147179d9 (d : HSMDatum D Ω κ) (x : d.R.X) (p : Ix κ) :
    ContinuousOn (fun z => d.R.lift x z p) (d.R.U x) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«resLift_continuousOn» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_resLift_continuousOn_12ac147179d9
