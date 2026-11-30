-- Prove2me | Theorems.hex_53.hex_ec.Thm_P2M_UpperTheory_Esk_EllipticFixedPointTerms_isEll_conj__d390c2f3ffab
-- name    : P2M_UpperTheory_Esk_EllipticFixedPointTerms_isEll_conj__d390c2f3ffab
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T21:29:08.775561+00:00
-- url     : https://prove2.me/theorems/53ec976e-9756-557d-8a97-6e917b679b4a
-- title:
--   P2 M Upper Theory Esk Elliptic Fixed Point Terms is Ell conj  d390c2f3ffab: P2 M Upper Theory Esk Elliptic Fixed Point Terms is Ell conj  d390c2f3ffab
-- statement:
--   The P2 M Upper Theory Esk Elliptic Fixed Point Terms is Ell conj  d390c2f3ffab construction uses the P2 M Upper Theory Esk Elliptic Fixed Point Terms is Ell conj  d390c2f3ffab property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/PfFell.lean#L41-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/PfFell.lean#L41-L46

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

theorem P2M_UpperTheory_Esk_EllipticFixedPointTerms_isEll_conj__d390c2f3ffab (D : Dat F I Gf) (hD : D.Ax) (hE : E0d) (δ γ : PG F) :
    IsEll (δ * γ * δ⁻¹) ↔ IsEll γ := by sorry

alias «UpperTheory».«Esk».«EllipticFixedPointTerms».«isEll_conj'» := P2M_UpperTheory_Esk_EllipticFixedPointTerms_isEll_conj__d390c2f3ffab
