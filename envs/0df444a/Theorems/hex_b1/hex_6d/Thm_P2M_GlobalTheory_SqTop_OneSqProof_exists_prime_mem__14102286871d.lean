-- Prove2me | Theorems.hex_b1.hex_6d.Thm_P2M_GlobalTheory_SqTop_OneSqProof_exists_prime_mem__14102286871d
-- name    : P2M_GlobalTheory_SqTop_OneSqProof_exists_prime_mem__14102286871d
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T16:40:49.556756+00:00
-- url     : https://prove2.me/theorems/b16dcfda-a7a1-5cc5-9d6a-a58c6a977110
-- title:
--   P2 M Global Theory Sq Top One Sq Proof exists prime mem  14102286871d: P2 M Global Theory Sq Top One Sq Proof exists prime mem  14102286871d
-- statement:
--   The P2 M Global Theory Sq Top One Sq Proof exists prime mem  14102286871d construction uses the P2 M Global Theory Sq Top One Sq Proof exists prime mem  14102286871d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OneSqStOfClaims.lean#L103-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OneSqStOfClaims.lean#L103-L109

import Mathlib
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_c8.hex_a1.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_AuxiliaryPrimeNeTypePrime
import Definitions.hex_53.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SumCompLeSumOfInjOn
import Definitions.hex_8b.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsRatios
import Definitions.hex_4a.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StepRatioAbsVwProd
import Definitions.hex_67.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_LocalArcIntegralityOfCmNormalisedTrivialisation
import Definitions.hex_14.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneSqStOfClaims
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Finset
open Formalism.DivisionValues (vw)
noncomputable section
open GlobalTheory GlobalTheory.SqTop GlobalTheory.SqTop.OneSqProof

theorem P2M_GlobalTheory_SqTop_OneSqProof_exists_prime_mem__14102286871d {K : Type} [Field K] [NumberField K] (w : Formalism.PairingDivisionLocalBalance.Pl K) :
    ∃ l : ℕ, l.Prime ∧ (l : 𝓞 K) ∈ w.asIdeal := by sorry

alias «GlobalTheory».«SqTop».«OneSqProof».«exists_prime_mem'» := P2M_GlobalTheory_SqTop_OneSqProof_exists_prime_mem__14102286871d
