-- Prove2me | Theorems.hex_82.hex_76.Thm_UpperTheory_Top_fieldChi
-- name    : UpperTheory.Top.fieldChi
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T06:17:47.592558+00:00
-- url     : https://prove2.me/theorems/82764996-d5f6-5825-be09-e1d0b0011d16
-- title:
--   Top: field Chi
-- statement:
--   The Top construction uses the field Chi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CharacterBoxes/FieldChi.lean#L20-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CharacterBoxes/FieldChi.lean#L20-L59

import Definitions.hex_1c.hex_d5.Def_Development_AutomorphicArithmetic_CharacterBoxes_TwistForm
import Definitions.hex_55.hex_a4.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_InertiaGaloisSymmetry_ExistsHostAxEven
import Definitions.hex_92.hex_b4.Def_Development_AutomorphicArithmetic_CoprimeRanks_SecondSetNoRelation
import Definitions.hex_4a.hex_b4.Def_Development_AutomorphicArithmetic_CharacterBoxes_OrdAny
import Definitions.hex_f7.hex_23.Def_Development_AutomorphicArithmetic_CharacterBoxes_KerChiAny
import Definitions.hex_0c.hex_12.Def_Development_AutomorphicArithmetic_CharacterBoxes_TwistAny
import Definitions.hex_24.hex_fb.Def_Development_AutomorphicArithmetic_CharacterBoxes_FieldChi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.HC Formalism.FrobeniusOrbits UpperTheory.Top HostParam.Seam

theorem UpperTheory.Top.fieldChi :
    ∀ ψ : PChar, ∃ c e0 : ℕ, 1 ≤ c ∧ ∀ e ≥ e0, ∀ q d b : ℕ, HostHyp q d → q ≠ 3 → Nat.Coprime ψ.N (q * d) → 4 * ψ.N ≤ b →
      (∀ p : ℕ, p.Prime → p ≠ 2 → p ≤ b → jacobiSym (-(d : ℤ)) p = 1) →
      ∃ (φ : Frame) (H : HostAx φ), φ.e = e ∧ φ.ord = c * 2 ^ e ∧ H.q = q ∧ H.d = d ∧ φ.o = (Level.cyc ψ).o ∧ FieldRows H.toHostRaw b ∧
        H.QS ∣ Nat.lcm (2 ^ (e + 2)) ψ.N ∧ H.QS ≤ 4 * ψ.N * φ.ord ∧
        H.KeptInXp (Level.cyc ψ).KEPT ∧ H.ExceptionalCharacterKept (Level.cyc ψ).KEPT (Level.cyc ψ).psK ∧
        KerChi ψ H.toHostRaw ∧ TwistForm ψ H.toHostRaw := by sorry
