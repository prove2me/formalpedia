-- Prove2me | Theorems.hex_b8.hex_98.Thm_UpperTheory_Esk_Dat_mk_smulX
-- name    : UpperTheory.Esk.Dat.mk_smulX
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:20:57.920747+00:00
-- url     : https://prove2.me/theorems/b8986d8f-a895-4534-8c68-fa8192d12b53
-- title:
--   Dat: mk smul X
-- statement:
--   The Dat construction uses the mk smul X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/MultivariableReproducingFormula.lean#L92-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/MultivariableReproducingFormula.lean#L92-L92

import Definitions.hex_b5.hex_8d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ComplexMinusRealLineMeasureCoordinates
import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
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
open UpperTheory UpperTheory.Esk
open UpperTheory.Esk.Dat
variable {F I Gf : Type} [Field F] [Group Gf] (D : Dat F I Gf)

theorem UpperTheory.Esk.Dat.mk_smulX (γ : GL (Fin 2) F) (z : D.Xs) : (γ : PG F) • z = D.act γ z := by sorry
