-- Prove2me | Theorems.hex_88.hex_da.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_HSMTransport_blk_isMultiHomog_iff_753467061c1a
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_HSMTransport_blk_isMultiHomog_iff_753467061c1a
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:22:40.055337+00:00
-- url     : https://prove2.me/theorems/88dac20e-7260-53a8-8e5a-7796feedc631
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel HSMTransport blk is Multi Homog iff 753467061c1a: P2 M Ground Theory Heights  Heights Hilbert Samuel HSMTransport blk is Multi Homog iff 753467061c1a
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel HSMTransport blk is Multi Homog iff 753467061c1a construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel HSMTransport blk is Multi Homog iff 753467061c1a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PHSMTransport.lean#L274-L293
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PHSMTransport.lean#L274-L293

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
variable {κ : Type} [Fintype κ]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_HSMTransport_blk_isMultiHomog_iff_753467061c1a (g : MRing (GlobalTheory κ)) (a : Unit → ℕ) :
    IsMultiHomog (ι := GlobalTheory κ) g a ↔ g.IsHomogeneous (a ()) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«HSMTransport».«blk_isMultiHomog_iff» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_HSMTransport_blk_isMultiHomog_iff_753467061c1a
