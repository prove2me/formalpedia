-- Prove2me | Theorems.hex_4a.hex_cd.Thm_PositivityTheory_Xgf_complexEmbedding_conjugate_conjugate
-- name    : PositivityTheory.Xgf.complexEmbedding_conjugate_conjugate
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T23:38:24.998053+00:00
-- url     : https://prove2.me/theorems/4acd2359-9c02-4f77-a92a-e63fb916ddbf
-- title:
--   Xgf: complex Embedding conjugate conjugate
-- statement:
--   The Xgf construction uses the complex Embedding conjugate conjugate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/ExistsIntegralPosDefPerturbation.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/ExistsIntegralPosDefPerturbation.lean#L11-L12

import Definitions.hex_d1.hex_4e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsRestMore
import Definitions.hex_7c.hex_e1.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_ExistsIntegerNearConjVector
import Definitions.hex_75.hex_3b.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_ExistsIntegralPosDefPerturbation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
noncomputable section
open PositivityTheory PositivityTheory.Xgf

theorem PositivityTheory.Xgf.complexEmbedding_conjugate_conjugate {E : Type} [Field E] (τ : E →+* ℂ) :
    ComplexEmbedding.conjugate (ComplexEmbedding.conjugate τ) = τ := by sorry
