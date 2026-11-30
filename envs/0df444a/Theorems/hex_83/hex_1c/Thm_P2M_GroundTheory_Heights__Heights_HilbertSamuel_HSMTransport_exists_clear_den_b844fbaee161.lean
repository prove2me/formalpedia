-- Prove2me | Theorems.hex_83.hex_1c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_HSMTransport_exists_clear_den_b844fbaee161
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_HSMTransport_exists_clear_den_b844fbaee161
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:22:38.893528+00:00
-- url     : https://prove2.me/theorems/831ca740-d53e-5a5b-9cfe-e697e185760e
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel HSMTransport exists clear den b844fbaee161: P2 M Ground Theory Heights  Heights Hilbert Samuel HSMTransport exists clear den b844fbaee161
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel HSMTransport exists clear den b844fbaee161 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel HSMTransport exists clear den b844fbaee161 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PHSMTransport.lean#L109-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PHSMTransport.lean#L109-L119

import Mathlib
import Definitions.hex_8d.hex_72.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_StepTStB
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_ff.hex_ae.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsHSMTransport
import Definitions.hex_24.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsKrullDimMatAct
import Definitions.hex_d7.hex_8c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PHSMTransport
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.AnForm.M MeasureTheory Filter Topology
open scoped ComplexConjugate
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.HSMTransport
variable {J : Type} [Fintype J]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_HSMTransport_exists_clear_den_b844fbaee161 (A : Matrix J J ℚ) : ∃ c : ℕ, c ≠ 0 ∧ ∀ i j, ∃ k : ℤ, (c : ℚ) * A i j = k := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«HSMTransport».«exists_clear_den» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_HSMTransport_exists_clear_den_b844fbaee161
