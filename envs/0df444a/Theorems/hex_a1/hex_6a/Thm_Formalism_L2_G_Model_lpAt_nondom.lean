-- Prove2me | Theorems.hex_a1.hex_6a.Thm_Formalism_L2_G_Model_lpAt_nondom
-- name    : Formalism.L2.G.Model.lpAt_nondom
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T18:34:46.378282+00:00
-- url     : https://prove2.me/theorems/a16aac6f-1551-5f7e-8ffe-869c2b6f1aa7
-- title:
--   Model: lp At nondom
-- statement:
--   The Model construction uses the lp At nondom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/LPBase.lean#L244-L254
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/LPBase.lean#L244-L254

import Definitions.hex_3f.hex_11.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_NablaLTwEqMap
import Definitions.hex_f5.hex_a9.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_LPBase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Model
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.G.LatticeSystems
variable {p n' : ℕ} {W Qq O Kf O' Kf' : Type} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [Field Qq]
  [Algebra W Qq] [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] [Field Kf'] [Algebra O' Kf']
  {ι : Qq →+* Kf} {σ : Qq ≃+* Qq} {j : W →+* O} {w : O} {φ : O →+* O'} {φK : Kf →+* Kf'}

theorem Formalism.L2.G.Model.lpAt_nondom (m r : ℕ) (lam0 : Fin n' → Fin (m + 1) → ℤ) (hd : ¬ IsDominant lam0) (t D : ℕ) (κ : ℝ)
    (cStar : ℕ) (L : Submodule W (Fin (m + 1) → Qq)) :
    LPprimeAt (O := O) p n' ι σ w r lam0 t D κ cStar L := by sorry
