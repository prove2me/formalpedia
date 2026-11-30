-- Prove2me | Theorems.hex_d7.hex_d0.Thm_Formalism_RepresentationBoundsCohomology_N1_mcomps_of_mem_span
-- name    : Formalism.RepresentationBoundsCohomology.N1.mcomps_of_mem_span
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T19:23:10.941897+00:00
-- url     : https://prove2.me/theorems/d7d0e2ba-976e-490e-8066-3a954266d7ce
-- title:
--   N1: mcomps of mem span
-- statement:
--   The N1 construction uses the mcomps of mem span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/WachProductBases/WachProductProofs/LemmaThreeTameExponent.lean#L120-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/WachProductBases/WachProductProofs/LemmaThreeTameExponent.lean#L120-L132

import Definitions.hex_21.hex_5a.Def_Formalism_WachLatticeTwists_WachProductBases_Statement
import Definitions.hex_23.hex_18.Def_Formalism_LagrangeIdealLifts_CocyclePolynomialDivision_CompsOfMemMap
import Definitions.hex_ff.hex_d8.Def_Formalism_WachLatticeTwists_WachProductBases_WachProductProofs_LemmaThreeTameExponent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.N1
open Finset
variable {ℓ : ℕ} {A : Type} [CommRing A] (φA : A →+* A) (ε : A)
  {D' D : Type} [AddCommGroup D'] [Module A D'] [AddCommGroup D] [Module A D] (Φ : D' →+ D)
  (N'' : Submodule A D')
variable (hΦ : ∀ (a : A) (x : D'), Φ (a • x) = φA a • Φ x)
include hΦ

theorem Formalism.RepresentationBoundsCohomology.N1.mcomps_of_mem_span (hℓ : 0 < ℓ) (hε : φA ε = ε ^ ℓ)
    (hU : ∀ g : A, ∃! e : Fin ℓ → A, g = ∑ i : Fin ℓ, ε ^ (i : ℕ) * φA (e i))
    {x : D} (hx : x ∈ Submodule.span A (Φ '' (N'' : Set D'))) : MComps ε Φ N'' ℓ x := by sorry
