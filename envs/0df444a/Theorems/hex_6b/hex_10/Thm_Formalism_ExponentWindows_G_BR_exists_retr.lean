-- Prove2me | Theorems.hex_6b.hex_10.Thm_Formalism_ExponentWindows_G_BR_exists_retr
-- name    : Formalism.ExponentWindows.G.BR.exists_retr
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T16:34:27.466713+00:00
-- url     : https://prove2.me/theorems/6b10aeec-bfdc-5117-8574-44af2e95c48d
-- title:
--   BR: exists retr
-- statement:
--   The BR construction uses the exists retr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Bridge.lean#L51-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Bridge.lean#L51-L58

import Mathlib
import Definitions.hex_68.hex_8b.Def_Formalism_DistinguishedUnitIdeals_BridgeLevelOf
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Definitions.hex_df.hex_bc.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Partners
import Definitions.hex_3b.hex_31.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_UnivPart
import Definitions.hex_36.hex_7f.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Bridge
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.G
open TensorProduct SlopeTestRemainingChoices PT
open Formalism.ExponentWindows.G.BR
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {ϖ : O} {r : ℕ}

theorem Formalism.ExponentWindows.G.BR.exists_retr (hϖ : Irreducible ϖ) (U : Submodule O (Fin r → O)) (hU : Saturated ϖ U) :
    ∃ π : (Fin r → O) →ₗ[O] (Fin r → O), (∀ v, π v ∈ U) ∧ ∀ v ∈ U, π v = v := by sorry
