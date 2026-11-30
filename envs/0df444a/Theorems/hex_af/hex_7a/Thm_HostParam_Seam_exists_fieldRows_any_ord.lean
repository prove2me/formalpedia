-- Prove2me | Theorems.hex_af.hex_7a.Thm_HostParam_Seam_exists_fieldRows_any_ord
-- name    : HostParam.Seam.exists_fieldRows_any_ord
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T03:52:34.455407+00:00
-- url     : https://prove2.me/theorems/af7a71ce-78e8-52d3-905c-7dd0753d77f6
-- title:
--   Seam: exists field Rows any ord
-- statement:
--   The Seam construction uses the exists field Rows any ord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CoprimeRanks/FieldAny.lean#L23-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CoprimeRanks/FieldAny.lean#L23-L51

import Definitions.hex_92.hex_b4.Def_Development_AutomorphicArithmetic_CoprimeRanks_SecondSetNoRelation
import Definitions.hex_86.hex_4c.Def_Development_AutomorphicArithmetic_CoprimeRanks_AnyFramewindow
import Definitions.hex_55.hex_a4.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_InertiaGaloisSymmetry_ExistsHostAxEven
import Definitions.hex_7e.hex_d0.Def_Development_AutomorphicArithmetic_CoprimeRanks_FieldAny
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.FrobeniusOrbits Formalism.HC
noncomputable section
open HostParam HostParam.Seam
variable {M : ℕ} [NeZero M] (Ξ : Subgroup (DirichletCharacter ℂ M))

theorem HostParam.Seam.exists_fieldRows_any_ord {e q d b : ℕ} (hH : HostHyp q d) (hq3 : q ≠ 3) (hc : Nat.Coprime M (q * d))
    (he : 4 * M ≤ 2 ^ e) (ho : Nat.card Ξ ^ 64 ≤ 2 ^ e) (hb : 4 * M ≤ b)
    (hs : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≤ b → jacobiSym (-(d : ℤ)) p = 1) :
    ∃ (φ : Frame) (H : HostAx φ), φ.ord = (AnyGrp.frame Ξ e).ord ∧ φ.e = e ∧ H.q = q ∧ H.d = d ∧ φ.o = Nat.card Ξ ∧ FieldRows H.toHostRaw b ∧
      H.QS ∣ Nat.lcm (2 ^ (e + 2)) M ∧ H.QS ≤ 4 * M * φ.ord ∧
      H.KeptInXp (Level.ofSub Ξ).KEPT ∧ H.ExceptionalCharacterKept (Level.ofSub Ξ).KEPT (Level.ofSub Ξ).psK ∧
      (Nat.Coprime M 15 → H.CoprimeFifteen) ∧ ((∃ j : ℕ, Nat.card Ξ = 2 ^ j) → φ.TwoGroup) ∧
      ((∀ χ ∈ Ξ, χ.Even) → H.MuPM ∧ H.KeptEqChat (Level.ofSub Ξ).KEPT) := by sorry
