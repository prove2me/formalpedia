-- Prove2me | Theorems.hex_aa.hex_ad.Thm_Formalism_RepresentationBoundsCohomology_N1_mcomps_add
-- name    : Formalism.RepresentationBoundsCohomology.N1.mcomps_add
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T19:15:29.558855+00:00
-- url     : https://prove2.me/theorems/aaada1e0-1699-488a-b142-eedb27769c35
-- title:
--   N1: mcomps add
-- statement:
--   The N1 construction uses the mcomps add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/WachProductBases/WachProductProofs/LemmaThreeTameExponent.lean#L51-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/WachProductBases/WachProductProofs/LemmaThreeTameExponent.lean#L51-L56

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

theorem Formalism.RepresentationBoundsCohomology.N1.mcomps_add {x y : D} (hx : MComps ε Φ N'' ℓ x) (hy : MComps ε Φ N'' ℓ y) :
    MComps ε Φ N'' ℓ (x + y) := by sorry
