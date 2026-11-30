-- Prove2me | Theorems.hex_bb.hex_ad.Thm_UpperTheory_V_Odd_yNear
-- name    : UpperTheory.V.Odd.yNear
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T03:54:12.041148+00:00
-- url     : https://prove2.me/theorems/bbad852b-d388-44ed-a13b-3703cdac2a46
-- title:
--   Odd: y Near
-- statement:
--   The Odd construction uses the y Near property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/OddResidueBounds/YNear.lean#L10-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/OddResidueBounds/YNear.lean#L10-L39

import Definitions.hex_21.hex_66.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_ZeroMemUnrHom
import Definitions.hex_92.hex_2d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_BernoulliNumbers_Expand
import Definitions.hex_e2.hex_a8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_BernoulliNumbers_Primden
import Definitions.hex_c5.hex_bc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StickelbergerElements_TwistedBernoulliValueCongrPowMulFirst
import Definitions.hex_ea.hex_5b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StickelbergerElements_Bridge
import Definitions.hex_65.hex_86.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StickelbergerElements_GroupRingIntAtDivSmulOfPadicValNatLe
import Definitions.hex_95.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_YNear
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.LDataCardLeFinrank UpperTheory.V.Base UpperTheory.V.Kum UpperTheory.V.Bern UpperTheory.V.B4 UpperTheory.V.B5 UpperTheory.V.Odd

theorem UpperTheory.V.Odd.yNear :
    ∀ (l : ℕ) [Fact l.Prime] (Γ : Type) [CommGroup Γ] [Finite Γ] (N : ℕ) [NeZero N] (φ : (ZMod N)ˣ →* Γ) (e a r : ℕ) (ha : a.Coprime N), Odd a → l ^ (r + ck l (e + 1) + 1) ∣ N → IntAt l r (yEl (e + 1) a ha φ - coefMap ℚ Γ (ytEl e a φ)) := by sorry
