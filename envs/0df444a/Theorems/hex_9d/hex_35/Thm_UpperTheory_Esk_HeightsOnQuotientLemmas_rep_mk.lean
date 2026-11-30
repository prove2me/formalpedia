-- Prove2me | Theorems.hex_9d.hex_35.Thm_UpperTheory_Esk_HeightsOnQuotientLemmas_rep_mk
-- name    : UpperTheory.Esk.HeightsOnQuotientLemmas.rep_mk
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T00:11:48.222694+00:00
-- url     : https://prove2.me/theorems/9d35fa21-501d-4466-88f5-5aa3677374f1
-- title:
--   Heights On Quotient Lemmas: rep mk
-- statement:
--   The Heights On Quotient Lemmas construction uses the rep mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/HeightsOnQuotientProof.lean#L14-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/HeightsOnQuotientProof.lean#L14-L16

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_67.hex_dd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_HeightsOnQuotientProof
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal NNReal ComplexConjugate
open UpperTheory UpperTheory.Esk UpperTheory.Esk.HeightsOnQuotientLemmas
open UpperTheory.Esk
variable {F I Gf : Type} [Field F] [Group Gf] [Fintype I] (D : Dat F I Gf)

theorem UpperTheory.Esk.HeightsOnQuotientLemmas.rep_mk (x : Gf) : ∃ h ∈ D.H, D.rep (show D.Om from (x : Gf ⧸ D.H)) = x * h := by sorry
