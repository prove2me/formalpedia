-- Prove2me | Theorems.hex_68.hex_fe.Thm_Formalism_MainNotions_Pf14_Re_mul
-- name    : Formalism.MainNotions.Pf14.Re_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T12:59:28.531191+00:00
-- url     : https://prove2.me/theorems/68fe351b-501e-5d17-85b3-10caea6e7a69
-- title:
--   Pf14: Re mul
-- statement:
--   The Pf14 construction uses the Re mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ScaleEdges/EdgeLatticeMulOfWeightSum.lean#L144-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ScaleEdges/EdgeLatticeMulOfWeightSum.lean#L144-L160

import Definitions.hex_fe.hex_05.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_ScaleNegMono
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_2b.hex_3e.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_EdgeLatticeMulOfWeightSum
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Pf14
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility MvPolynomial
variable {O Kf : Type} [CommRing O] [Field Kf] [Algebra O Kf] {n' m : ℕ}
variable {W Qq : Type} [CommRing W] [Field Qq] [Algebra W Qq]

theorem Formalism.MainNotions.Pf14.Re_mul (D : Formalism.BasicNotions.D7) (hM : tableLineDegreeFive.LevelPrimesProviso D) (p : ℕ) (ι : Qq →+* Kf) (σ : Qq ≃+* Qq) (w : O)
    (hw : algebraMap O Kf w ≠ 0) (r : ℕ)
    {lam mu nu : Fin n' → Fin (m + 1) → ℤ} (hnu : nu = lam + mu)
    (h1 : IsDominant lam) (h2 : IsDominant mu) (e : Edge W Qq (m + 1)) (a b : ℤ)
    {x : Vsp Kf lam} {y : Vsp Kf mu} {z : Vsp Kf nu}
    (hz : (z : MvPolynomial (Fin n' × (Fin (m + 1) × Fin (m + 1))) Kf) = x * y)
    (hx : x ∈ scale (algebraMap O Kf w ^ a) (Re p ι σ w r lam e))
    (hy : y ∈ scale (algebraMap O Kf w ^ b) (Re p ι σ w r mu e)) :
    z ∈ scale (algebraMap O Kf w ^ (a + b)) (Re p ι σ w r nu e) := by sorry
