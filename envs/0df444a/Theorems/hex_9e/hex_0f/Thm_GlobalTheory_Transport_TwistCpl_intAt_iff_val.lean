-- Prove2me | Theorems.hex_9e.hex_0f.Thm_GlobalTheory_Transport_TwistCpl_intAt_iff_val
-- name    : GlobalTheory.Transport.TwistCpl.intAt_iff_val
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T18:01:11.02914+00:00
-- url     : https://prove2.me/theorems/9e0f189a-fdf9-5dc6-ad82-5e893c7124e4
-- title:
--   Twist Cpl: int At iff val
-- statement:
--   The Twist Cpl construction uses the int At iff val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/BeforeLastStepDatumTransportBadPrime.lean#L16-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/BeforeLastStepDatumTransportBadPrime.lean#L16-L28

import Mathlib
import Definitions.hex_dd.hex_88.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SplitPart
import Definitions.hex_6a.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CongAt
import Definitions.hex_fd.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PsiAtTransport
import Definitions.hex_e2.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TwistPrimeCongruentMapsFrameReadingsBoundStatement
import Definitions.hex_df.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTupleUnitaryFormsEquivPeriodRowForms
import Definitions.hex_96.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BeforeLastStepDatumTransportBadPrime
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_4e.hex_37.Thm_GlobalTheory_Proof_IntegralPowerExpansion_intAt_iff_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Transport GlobalTheory.Transport.TwistCpl
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.TopStep
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.Transport.TwistCpl.intAt_iff_val (P : HeightOneSpectrum (𝓞 E)) (a : E) : IntAt P a ↔ P.valuation E a ≤ 1 := by sorry
