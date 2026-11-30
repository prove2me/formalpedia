-- Prove2me | Theorems.hex_b2.hex_fb.Thm_UpperTheory_V_U3_adRep_baseLift_apply
-- name    : UpperTheory.V.U3.adRep_baseLift_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T02:30:42.107027+00:00
-- url     : https://prove2.me/theorems/b2fbfcfc-cee1-4d1c-821c-4fc9469b8487
-- title:
--   U3: ad Rep base Lift apply
-- statement:
--   The U3 construction uses the ad Rep base Lift apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeGroups/AdRepBaseLiftApply.lean#L18-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeGroups/AdRepBaseLiftApply.lean#L18-L39

import Definitions.hex_dd.hex_49.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_BaseRepGL3NormalisedOfPsiEqOne
import Definitions.hex_80.hex_ab.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_AdRepBaseLiftApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix UpperTheory.V.U3

theorem UpperTheory.V.U3.adRep_baseLift_apply :
    ∀ {G R : Type} [Group G] [CommRing R] (η : G →* ℤˣ) (Ψ : G →* Rˣ) (g : G) (X : Matrix (Fin 3) (Fin 3) R) (a b : Fin 3),
    adRep (r0 η Ψ) g X a b = ((Ψ g ^ wt a b : Rˣ) : R) * (if η g = 1 then X a b else -X b.rev a.rev) := by sorry
