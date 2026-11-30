-- Prove2me | Theorems.hex_93.hex_4b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_HSMTransport_arith_tr_cbb66e93233e
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_HSMTransport_arith_tr_cbb66e93233e
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:22:38.028997+00:00
-- url     : https://prove2.me/theorems/934b95ce-5fe5-5891-a27b-ec96c2f03fe5
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel HSMTransport arith tr cbb66e93233e: P2 M Ground Theory Heights  Heights Hilbert Samuel HSMTransport arith tr cbb66e93233e
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel HSMTransport arith tr cbb66e93233e construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel HSMTransport arith tr cbb66e93233e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PHSMTransport.lean#L417-L432
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PHSMTransport.lean#L417-L432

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
variable {D : ℕ} {Ω : Type} [Field Ω] [CharZero Ω] {κ : Type} [Fintype κ] [DecidableEq (Ix κ)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_HSMTransport_arith_tr_cbb66e93233e (hK : KrullDimMatAct.Statement) (d : HSMDatum D Ω κ) {B B' : Matrix (Ix κ) (Ix κ) ℚ}
    (hB : IsInvMat B) (hB'B : B' * B = 1) : IsArithVar (ι := GlobalTheory κ) (coordIdeal ℤ (matAct B d.x)) (D + 1) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«HSMTransport».«arith_tr» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_HSMTransport_arith_tr_cbb66e93233e
