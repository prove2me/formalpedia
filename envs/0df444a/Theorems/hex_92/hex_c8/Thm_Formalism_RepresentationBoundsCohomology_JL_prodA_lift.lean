-- Prove2me | Theorems.hex_92.hex_c8.Thm_Formalism_RepresentationBoundsCohomology_JL_prodA_lift
-- name    : Formalism.RepresentationBoundsCohomology.JL.prodA_lift
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T21:07:39.068953+00:00
-- url     : https://prove2.me/theorems/92c83c88-12cf-5929-981e-9aeb6e55230e
-- title:
--   JL: prod A lift
-- statement:
--   The JL construction uses the prod A lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/SplitLocalLifts/SplitLocalLiftProofs/NatCastPowSmul.lean#L40-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/SplitLocalLifts/SplitLocalLiftProofs/NatCastPowSmul.lean#L40-L47

import Definitions.hex_9f.hex_34.Def_Formalism_WachLatticeTwists_SplitLocalLifts_Statement
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_d4.hex_49.Def_Formalism_WachLatticeTwists_SplitLocalLifts_SplitLocalLiftProofs_NatCastPowSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.JL
open Formalism.CoboundaryTransfers Formalism.RepresentationBoundsCohomology.N2

theorem Formalism.RepresentationBoundsCohomology.JL.prodA_lift (ℓ : ℕ) [Fact ℓ.Prime] {H₁ H₂ : Type} [AddCommGroup H₁] [Module ℤ_[ℓ] H₁]
    [AddCommGroup H₂] [Module ℤ_[ℓ] H₂] (Hf₁ : Submodule ℤ_[ℓ] H₁) (Hf₂ : Submodule ℤ_[ℓ] H₂)
    (g : H₁ →ₗ[ℤ_[ℓ]] H₂) (e : ℕ) (h : ProdA ℓ Hf₁ Hf₂ g e) : LiftZ ℓ Hf₁ Hf₂ g e := by sorry
