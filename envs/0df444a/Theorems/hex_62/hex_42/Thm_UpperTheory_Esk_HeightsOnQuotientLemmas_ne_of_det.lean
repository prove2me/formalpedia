-- Prove2me | Theorems.hex_62.hex_42.Thm_UpperTheory_Esk_HeightsOnQuotientLemmas_ne_of_det
-- name    : UpperTheory.Esk.HeightsOnQuotientLemmas.ne_of_det
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T00:11:19.488396+00:00
-- url     : https://prove2.me/theorems/6242e856-fb48-5ae6-b78b-9b91c9c61ea6
-- title:
--   Heights On Quotient Lemmas: ne of det
-- statement:
--   The Heights On Quotient Lemmas construction uses the ne of det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/HeightsOnQuotientProof.lean#L130-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/HeightsOnQuotientProof.lean#L130-L133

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

theorem UpperTheory.Esk.HeightsOnQuotientLemmas.ne_of_det {s s' : Fin 2 → F} (hd : s 0 * s' 1 - s 1 * s' 0 ≠ 0) : s ≠ 0 ∧ s' ≠ 0 := by sorry
