-- Prove2me | Theorems.hex_80.hex_10.Thm_UpperTheory_Esk_ImaginaryPartBound_kap_inv
-- name    : UpperTheory.Esk.ImaginaryPartBound.kap_inv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T00:12:50.2963+00:00
-- url     : https://prove2.me/theorems/80108a34-bfcd-4f91-a795-d851d1c0e80d
-- title:
--   Imaginary Part Bound: kap inv
-- statement:
--   The Imaginary Part Bound construction uses the kap inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/ImaginaryPartBoundProof.lean#L128-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/ImaginaryPartBoundProof.lean#L128-L131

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

theorem UpperTheory.Esk.ImaginaryPartBound.kap_inv (hB : B1b) (γ : PG F) (z w : D.Xs) (v : I) :
    kap ((γ • z : X I) v) ((γ • w : X I) v) = kap ((z : X I) v) ((w : X I) v) := by sorry
