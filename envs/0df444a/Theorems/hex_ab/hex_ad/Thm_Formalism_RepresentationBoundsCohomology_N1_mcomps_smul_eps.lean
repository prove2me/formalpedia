-- Prove2me | Theorems.hex_ab.hex_ad.Thm_Formalism_RepresentationBoundsCohomology_N1_mcomps_smul_eps
-- name    : Formalism.RepresentationBoundsCohomology.N1.mcomps_smul_eps
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T19:28:13.683713+00:00
-- url     : https://prove2.me/theorems/abad1894-b57f-4641-a6be-e78207e94d7c
-- title:
--   N1: mcomps smul eps
-- statement:
--   The N1 construction uses the mcomps smul eps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/WachProductBases/WachProductProofs/LemmaThreeTameExponent.lean#L69-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/WachProductBases/WachProductProofs/LemmaThreeTameExponent.lean#L69-L85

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

theorem Formalism.RepresentationBoundsCohomology.N1.mcomps_smul_eps (hℓ : 0 < ℓ) (hε : φA ε = ε ^ ℓ) {x : D} (hx : MComps ε Φ N'' ℓ x) :
    MComps ε Φ N'' ℓ (ε • x) := by sorry
