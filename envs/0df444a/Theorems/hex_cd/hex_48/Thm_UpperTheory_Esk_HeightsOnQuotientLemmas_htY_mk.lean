-- Prove2me | Theorems.hex_cd.hex_48.Thm_UpperTheory_Esk_HeightsOnQuotientLemmas_htY_mk
-- name    : UpperTheory.Esk.HeightsOnQuotientLemmas.htY_mk
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:28:27.478802+00:00
-- url     : https://prove2.me/theorems/cd489350-0b6f-55ee-8f73-4f01ab025f5f
-- title:
--   Heights On Quotient Lemmas: ht Y mk
-- statement:
--   The Heights On Quotient Lemmas construction uses the ht Y mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/HeightsOnQuotientProof.lean#L18-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/HeightsOnQuotientProof.lean#L18-L22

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

theorem UpperTheory.Esk.HeightsOnQuotientLemmas.htY_mk (hA : D.Ax) (s : Fin 2 → F) (hs : s ≠ 0) (z : D.Xs) (x : Gf) :
    D.HtY s ((x : Gf ⧸ D.H), z) = D.Ht s z x := by sorry
