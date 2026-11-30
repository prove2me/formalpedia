-- Prove2me | Theorems.hex_6a.hex_0e.Thm_GlobalTheory_ModuLR_finiteIntegers_compact_secondCountable_t2
-- name    : GlobalTheory.ModuLR.finiteIntegers_compact_secondCountable_t2
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T02:28:13.051932+00:00
-- url     : https://prove2.me/theorems/6a0e6690-35c5-584e-a8b7-d36c3563932f
-- title:
--   Modu LR: finite Integers compact second Countable t2
-- statement:
--   The Modu LR construction uses the finite Integers compact second Countable t2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FiniteIntegersTopology.lean#L10-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FiniteIntegersTopology.lean#L10-L20

import Mathlib
import Definitions.hex_23.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MulVecCEApply
import Definitions.hex_9b.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceTensorProductFiniteExtension
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_34.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteIntegersTopology
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology Matrix NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx GlobalTheory.ModuLR
open scoped NNReal ENNReal TensorProduct
open GlobalTheory GlobalTheory.ModuLR

theorem GlobalTheory.ModuLR.finiteIntegers_compact_secondCountable_t2 : ∀ (F : Type) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F))), CompactSpace (OPart F S) ∧ SecondCountableTopology (OPart F S) ∧ T2Space (OPart F S) := by sorry
