-- Prove2me | Theorems.hex_4a.hex_ca.Thm_GlobalTheory_twDat_psi_valuesIn_LL
-- name    : GlobalTheory.twDat_psi_valuesIn_LL
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T12:37:17.322344+00:00
-- url     : https://prove2.me/theorems/4aca9c45-e36a-5e40-9514-2c9c0c4a2db6
-- title:
--   Global Theory: tw Dat psi values In LL
-- statement:
--   The Global Theory construction uses the tw Dat psi values In LL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/TwDatPsiValuesInLL.lean#L8-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/TwDatPsiValuesInLL.lean#L8-L27

import Mathlib
import Definitions.hex_f0.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NonzeroPlacesOverPrimes
import Definitions.hex_b3.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_TwDatPsiValuesInLL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory

theorem GlobalTheory.twDat_psi_valuesIn_LL : ∀ (B : Base) (T : TwDat B), Coh B T → ∀ v, (T.psi v).ValuesIn 0 B.embLL := by sorry
