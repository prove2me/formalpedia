-- Prove2me | Theorems.hex_5b.hex_35.Thm_UpperTheory_Esk_ImaginaryPartBound_fiber_fin
-- name    : UpperTheory.Esk.ImaginaryPartBound.fiber_fin
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T00:12:12.17777+00:00
-- url     : https://prove2.me/theorems/5b35cde9-6f4d-4ba1-b6e4-aa915144a140
-- title:
--   Imaginary Part Bound: fiber fin
-- statement:
--   The Imaginary Part Bound construction uses the fiber fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/ImaginaryPartBoundProof.lean#L307-L361
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/ImaginaryPartBoundProof.lean#L307-L361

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

theorem UpperTheory.Esk.ImaginaryPartBound.fiber_fin (hB : B1b) (hC : B1c) (hE : E0d) (hM : Mult) (hD : D.Ax) (C c Cm : ℝ) (hc : 0 < c)
    (Ws : Set D.Om) (a : Gf) (k : D.Om × D.Om × (I → Bool)) :
    (Prod.fst '' {q | Good D C c Cm Ws a q ∧ key D q = k}).Finite := by sorry
