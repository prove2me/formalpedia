-- Prove2me | Theorems.hex_a2.hex_0c.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_SvG_cast
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.SvG_cast
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:23:31.453713+00:00
-- url     : https://prove2.me/theorems/a20c6788-af8b-5e1b-9622-ad87589845a4
-- title:
--   Pf: Sv G cast
-- statement:
--   The Pf construction uses the Sv G cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/StabilizerCount.lean#L376-L382
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/StabilizerCount.lean#L376-L382

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_0c.hex_19.Def_Formalism_ThetaLogCoordinates_ProductIdealMonotone_ProductIdealProofs_ElementarySymmetricExpBound
import Definitions.hex_73.hex_be.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_StabilizerCount
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators Pointwise
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.G0 Formalism.MainNotions.G.LatticeSystems
variable {p : ℕ}
open Formalism.BasicNotions
variable {D : Formalism.BasicNotions.D7} {L : SizeData₂ D}

theorem Formalism.MainNotions.FormalGroupSystem.Pf.SvG_cast (X : Inst D L) (K : Consts) (a b : HH D → ℤ) (q : ℕ) (t0 : HH D) :
    ((⌈Formalism.MainNotions.G.Sv X K a b q t0⌉.toNat : ℕ) : ℝ) = Formalism.MainNotions.G.Sv X K a b q t0 := by sorry
