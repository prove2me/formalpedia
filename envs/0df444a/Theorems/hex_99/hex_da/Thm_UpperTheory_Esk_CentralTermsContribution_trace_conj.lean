-- Prove2me | Theorems.hex_99.hex_da.Thm_UpperTheory_Esk_CentralTermsContribution_trace_conj
-- name    : UpperTheory.Esk.CentralTermsContribution.trace_conj
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T00:08:37.688357+00:00
-- url     : https://prove2.me/theorems/99da3c36-ea3d-454d-afb3-6c0da1b0fbca
-- title:
--   Central Terms Contribution: trace conj
-- statement:
--   The Central Terms Contribution construction uses the trace conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/PfFcen.lean#L7-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/PfFcen.lean#L7-L10

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_75.hex_36.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_PfFcen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open UpperTheory UpperTheory.Esk UpperTheory.Esk.CentralTermsContribution

theorem UpperTheory.Esk.CentralTermsContribution.trace_conj {F : Type} [Field F] (γ δ : GL (Fin 2) F) :
    ((δ * γ * δ⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F).trace = (γ : Matrix (Fin 2) (Fin 2) F).trace := by sorry
