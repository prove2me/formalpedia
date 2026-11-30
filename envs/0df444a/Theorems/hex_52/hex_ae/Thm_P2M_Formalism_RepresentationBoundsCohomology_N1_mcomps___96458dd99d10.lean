-- Prove2me | Theorems.hex_52.hex_ae.Thm_P2M_Formalism_RepresentationBoundsCohomology_N1_mcomps___96458dd99d10
-- name    : P2M_Formalism_RepresentationBoundsCohomology_N1_mcomps___96458dd99d10
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T22:43:36.211113+00:00
-- url     : https://prove2.me/theorems/52ae3865-cd1c-552a-98e1-0c0cf2b8a929
-- title:
--   P2 M Formalism Representation Bounds Cohomology N1 mcomps   96458dd99d10: P2 M Formalism Representation Bounds Cohomology N1 mcomps   96458dd99d10
-- statement:
--   The P2 M Formalism Representation Bounds Cohomology N1 mcomps   96458dd99d10 construction uses the P2 M Formalism Representation Bounds Cohomology N1 mcomps   96458dd99d10 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/WachProductBases/WachProductProofs/LemmaThreeTameExponent.lean#L108-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/WachProductBases/WachProductProofs/LemmaThreeTameExponent.lean#L108-L118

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

theorem P2M_Formalism_RepresentationBoundsCohomology_N1_mcomps___96458dd99d10 (hℓ : 0 < ℓ) {n : D'} (hn : n ∈ N'') : MComps ε Φ N'' ℓ (Φ n) := by sorry

alias «Formalism».«RepresentationBoundsCohomology».«N1».«mcomps_Φ» := P2M_Formalism_RepresentationBoundsCohomology_N1_mcomps___96458dd99d10
