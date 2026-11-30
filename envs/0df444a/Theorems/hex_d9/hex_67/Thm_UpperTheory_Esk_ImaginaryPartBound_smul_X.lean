-- Prove2me | Theorems.hex_d9.hex_67.Thm_UpperTheory_Esk_ImaginaryPartBound_smul_X
-- name    : UpperTheory.Esk.ImaginaryPartBound.smul_X
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:29:08.112312+00:00
-- url     : https://prove2.me/theorems/d9676312-42ec-4701-8a37-e39a79be115d
-- title:
--   Imaginary Part Bound: smul X
-- statement:
--   The Imaginary Part Bound construction uses the smul X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/ImaginaryPartBoundProof.lean#L116-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/ImaginaryPartBoundProof.lean#L116-L122

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_f4.hex_07.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ImaginaryPartBoundProof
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
open UpperTheory UpperTheory.Esk UpperTheory.Esk.ImaginaryPartBound
open UpperTheory.Esk
variable {F I Gf : Type} [Field F] [Group Gf] [Fintype I] (D : Dat F I Gf)

theorem UpperTheory.Esk.ImaginaryPartBound.smul_X (γ : PG F) (z : D.Xs) (v : I) : (γ • z : X I) v = D.r v γ.out • (z : X I) v := by sorry
