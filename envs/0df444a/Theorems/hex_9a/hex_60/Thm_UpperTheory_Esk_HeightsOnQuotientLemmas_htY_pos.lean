-- Prove2me | Theorems.hex_9a.hex_60.Thm_UpperTheory_Esk_HeightsOnQuotientLemmas_htY_pos
-- name    : UpperTheory.Esk.HeightsOnQuotientLemmas.htY_pos
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T00:19:14.685076+00:00
-- url     : https://prove2.me/theorems/9a600b10-3f2b-504b-86e5-067022a1af55
-- title:
--   Heights On Quotient Lemmas: ht Y pos
-- statement:
--   The Heights On Quotient Lemmas construction uses the ht Y pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/HeightsOnQuotientProof.lean#L108-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/HeightsOnQuotientProof.lean#L108-L110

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

theorem UpperTheory.Esk.HeightsOnQuotientLemmas.htY_pos (hA : D.Ax) (s : Fin 2 → F) (hs : s ≠ 0) (y : D.Y) : 0 < D.HtY s y := by sorry
