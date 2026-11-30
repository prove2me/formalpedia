-- Prove2me | Theorems.hex_b5.hex_bc.Thm_UpperTheory_Esk_ImaginaryPartBound_htY_e
-- name    : UpperTheory.Esk.ImaginaryPartBound.htY_e
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:29:37.095802+00:00
-- url     : https://prove2.me/theorems/b5bcdc45-196e-4524-bd33-677e8b4ef90a
-- title:
--   Imaginary Part Bound: ht Y e
-- statement:
--   The Imaginary Part Bound construction uses the ht Y e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/ImaginaryPartBoundProof.lean#L185-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/ImaginaryPartBoundProof.lean#L185-L187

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

theorem UpperTheory.Esk.ImaginaryPartBound.htY_e (ω : D.Om) (z : D.Xs) :
    D.HtY ![0, 1] (ω, z) = (∏ v, |((z : X I) v).1.im|) * D.hf ![0, 1] (D.rep ω) := by sorry
