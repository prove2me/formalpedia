-- Prove2me | Theorems.hex_7d.hex_4c.Thm_GlobalTheory_CsdBack_conjOp_involutive
-- name    : GlobalTheory.CsdBack.conjOp_involutive
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T18:47:18.849173+00:00
-- url     : https://prove2.me/theorems/7d4c1950-5b5f-5b65-bab1-92cf33062ed5
-- title:
--   Csd Back: conj Op involutive
-- statement:
--   The Csd Back construction uses the conj Op involutive property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ConjOpInvolutive.lean#L27-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ConjOpInvolutive.lean#L27-L33

import Mathlib
import Definitions.hex_63.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_DualIsConjByOne
import Definitions.hex_a3.hex_4c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsSpanFormsNeBot_6dc011777b75f87a
import Definitions.hex_e7.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsNormalisedThetaSub
import Definitions.hex_7f.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FunctionalFixedByIdempotentRepresentedStatement
import Definitions.hex_2b.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIdempotentFiniteRankAdjointCuspidalStatement
import Definitions.hex_b1.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsConjSelfDualOfInvTransposeIsoCmConjStatement
import Definitions.hex_70.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CuspRepDualIsoOfCommonRepresentedFunctionalStatement
import Definitions.hex_2f.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ConjOpInvolutive
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.L2.Host GlobalTheory.CuspRep GlobalTheory.ContraPair
open GlobalTheory GlobalTheory.CsdBack

theorem GlobalTheory.CsdBack.conjOp_involutive {L : Type} [Field L] [NumberField L] [IsCMField L] {a : ℕ} :
    Function.Involutive (conjOp : Op L a → Op L a) := by sorry
