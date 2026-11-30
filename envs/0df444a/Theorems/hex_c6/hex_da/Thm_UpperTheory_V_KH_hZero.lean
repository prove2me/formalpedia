-- Prove2me | Theorems.hex_c6.hex_da.Thm_UpperTheory_V_KH_hZero
-- name    : UpperTheory.V.KH.hZero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T00:19:59.007807+00:00
-- url     : https://prove2.me/theorems/c6daa32d-b101-5637-ba91-8b03f056c9f8
-- title:
--   KH: h Zero
-- statement:
--   The KH construction uses the h Zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/TorsionBoundsChains/QuotientsEquivOfKerEq.lean#L60-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/TorsionBoundsChains/QuotientsEquivOfKerEq.lean#L60-L97

import Definitions.hex_dd.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_FaceDSingle
import Definitions.hex_20.hex_6e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_KerOrb
import Definitions.hex_0f.hex_ae.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_QuotientsEquivOfKerEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory UpperTheory.V.KH

theorem UpperTheory.V.KH.hZero :
    ∀ (G X : Type) [Group G] [MulAction G X] (M : Rep ℤ G) (e : permRep G X ⟶ M) (S : Set (X →₀ ℤ)),
      Function.Surjective e.hom → (∀ f : X →₀ ℤ, e.hom f = 0 ↔ f ∈ Submodule.span ℤ S) →
      Nonempty (groupHomology M 0 ≃+ ((MulAction.orbitRel.Quotient G X →₀ ℤ) ⧸
        Submodule.span ℤ (Finsupp.mapDomain
          (Quotient.mk (MulAction.orbitRel G X) : X → MulAction.orbitRel.Quotient G X) '' S))) := by sorry
