-- Prove2me | Theorems.hex_86.hex_85.Thm_UpperTheory_Esk_EllipticFixedPointTerms_isEll_conj
-- name    : UpperTheory.Esk.EllipticFixedPointTerms.isEll_conj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T21:29:08.72577+00:00
-- url     : https://prove2.me/theorems/8685e831-dae4-55ea-a504-e5421d6c1c57
-- title:
--   Elliptic Fixed Point Terms: is Ell conj
-- statement:
--   The Elliptic Fixed Point Terms construction uses the is Ell conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/PfFell.lean#L23-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/PfFell.lean#L23-L39

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_70.hex_c7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_PfFell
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
open UpperTheory UpperTheory.Esk UpperTheory.Esk.EllipticFixedPointTerms
open UpperTheory.Esk
variable {F I Gf : Type} [Field F] [Group Gf] [Fintype I]

theorem UpperTheory.Esk.EllipticFixedPointTerms.isEll_conj (D : Dat F I Gf) (hD : D.Ax) (hE : E0d) (γ δ : GL (Fin 2) F) :
    IsEll ((δ : PG F) * (γ : PG F) * (δ : PG F)⁻¹) ↔ IsEll (γ : PG F) := by sorry
