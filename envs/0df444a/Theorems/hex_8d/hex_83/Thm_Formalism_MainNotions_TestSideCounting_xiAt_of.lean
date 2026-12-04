-- Prove2me | Theorems.hex_8d.hex_83.Thm_Formalism_MainNotions_TestSideCounting_xiAt_of
-- name    : Formalism.MainNotions.TestSideCounting.xiAt_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T15:05:43.998157+00:00
-- url     : https://prove2.me/theorems/8d830da6-0d58-53b0-8b7d-524a286afb43
-- title:
--   Test Side Counting: xi At of
-- statement:
--   The Test Side Counting construction uses the xi At of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/Lemma4ElementZero.lean#L75-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/Lemma4ElementZero.lean#L75-L110

import Definitions.hex_84.hex_54.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_OneSidedLemma4Realisable
import Definitions.hex_79.hex_9c.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_Lemma4ElementZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideCounting
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14
variable (p n' : ℕ) [Fact p.Prime] [NeZero n'] {W Qq O Kf : Type} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W]
  [Field Qq] [Algebra W Qq] [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf]
  [Algebra O Kf] [Algebra (WF p n') O] (ι : Qq →+* Kf) (σ : Qq ≃+* Qq) {j : W →+* O} (w : O) {m : ℕ} (r : ℕ)
  (TT : Finset (Fin n')) (lam0 : Fin n' → Fin (m + 1) → ℤ)
variable {p n' ι σ w r TT lam0}

theorem Formalism.MainNotions.TestSideCounting.xiAt_of {K : ℕ} [NeZero r] [NeZero K] {hk : m + 1 = r + K} {Fr : Frames n' r} {N₁ G' : ℕ} {Y : ℝ}
    {c0 cP κ : ℕ} {bT bD : ℝ} {e : Edge W Qq (m + 1)} {g : Matrix (Fin (m + 1)) (Fin (m + 1)) (WF p n')} {nb : ℕ}
    {FsB : Fin nb → ↥((Pol (KK O) (ι := Fin n') (m + 1) (dT TT lam0)).restrictScalars O)}
    {Θ : ↥((Pol (KK O) (ι := Fin n') (m + 1) (dT TT lam0)).restrictScalars O) ≃ₗ[O]
      ↥(Vsp Kf (flW (m := m) (dT TT lam0)))}
    (hN : XiAtN p n' ι σ w r TT lam0 K hk Fr N₁ G' Y c0 cP κ bD e g FsB Θ)
    (hD : NDAt p n' w r TT lam0 c0 bT g FsB) :
    XiAt p n' ι σ w r TT lam0 K hk Fr N₁ G' Y c0 cP κ bT bD e g FsB Θ := by sorry
