-- Prove2me | Theorems.hex_78.hex_46.Thm_P2M_GlobalTheory_SerOSys_ZSum_zIdem_eq_charIdem__819a52b3474f
-- name    : P2M_GlobalTheory_SerOSys_ZSum_zIdem_eq_charIdem__819a52b3474f
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T11:25:48.885507+00:00
-- url     : https://prove2.me/theorems/78469578-965f-4dd1-9f78-8b321f5c4ac2
-- title:
--   P2 M Global Theory Ser OSys ZSum z Idem eq char Idem  819a52b3474f: P2 M Global Theory Ser OSys ZSum z Idem eq char Idem  819a52b3474f
-- statement:
--   The P2 M Global Theory Ser OSys ZSum z Idem eq char Idem  819a52b3474f construction uses the P2 M Global Theory Ser OSys ZSum z Idem eq char Idem  819a52b3474f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CentralIdempotentsSimpleFDRepFiniteFinsumEqOne.lean#L23-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CentralIdempotentsSimpleFDRepFiniteFinsumEqOne.lean#L23-L25

import Definitions.hex_69.hex_67.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoeffZeroNeOfMonicIrr
import Definitions.hex_3a.hex_4f.Def_Formalism_PadicSubsetSums_CentralIdempotents_HCDisjointO
import Definitions.hex_c4.hex_48.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DetCharacterMemPrincipalCongruenceFixedVectors
import Definitions.hex_8c.hex_ef.Def_Formalism_PadicSubsetSums_CentralIdempotents_GaloisConjCentralIdempotent
import Definitions.hex_fc.hex_1c.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_CharIdem
import Definitions.hex_0d.hex_45.Def_Formalism_PadicSubsetSums_StableGradedCounts_CentralIdempotentsSumOne
import Definitions.hex_27.hex_b1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GreenLabelSurjective_Simple
import Definitions.hex_ea.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RepIsoOfSimpleOfCentralIdempotentEq
import Definitions.hex_0f.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSimpleModuleOfFinrankEnd
import Definitions.hex_e1.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CentralIdempotentsSimpleFDRepFiniteFinsumEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.IrreducibleCountingLemmas.TYPES Formalism.L2.NT GlobalTheory.SerOSys
open Polynomial CategoryTheory
open GlobalTheory GlobalTheory.SerOSys GlobalTheory.SerOSys.ZSum
variable {Γ : Type} [Group Γ] [Fintype Γ]

theorem P2M_GlobalTheory_SerOSys_ZSum_zIdem_eq_charIdem__819a52b3474f (τ : FDRep ℂ Γ) : zIdem τ = PI.CharIdem.charIdem τ := by sorry

alias «GlobalTheory».«SerOSys».«ZSum».«zIdem_eq_charIdem'» := P2M_GlobalTheory_SerOSys_ZSum_zIdem_eq_charIdem__819a52b3474f
