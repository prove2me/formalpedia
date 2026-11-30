-- Prove2me | Theorems.hex_50.hex_96.Thm_UpperTheory_Esk_HeightsOnQuotientLemmas_fac
-- name    : UpperTheory.Esk.HeightsOnQuotientLemmas.fac
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T00:19:58.98759+00:00
-- url     : https://prove2.me/theorems/50965971-131d-45be-b14c-a988d29c421b
-- title:
--   Heights On Quotient Lemmas: fac
-- statement:
--   The Heights On Quotient Lemmas construction uses the fac property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/HeightsOnQuotientProof.lean#L34-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/HeightsOnQuotientProof.lean#L34-L46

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

theorem UpperTheory.Esk.HeightsOnQuotientLemmas.fac (g : GL (Fin 2) ℝ) (z : P) (a b : ℝ) :
    |(g • z).1.im| / ‖(a : ℂ) * (g • z).1 + b‖ ^ 2 =
      |g.val.det| * (|z.1.im| / ‖((a * g 0 0 + b * g 1 0 : ℝ) : ℂ) * z.1 + ((a * g 0 1 + b * g 1 1 : ℝ) : ℂ)‖ ^ 2) := by sorry
