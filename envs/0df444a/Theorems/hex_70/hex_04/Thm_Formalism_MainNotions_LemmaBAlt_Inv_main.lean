-- Prove2me | Theorems.hex_70.hex_04.Thm_Formalism_MainNotions_LemmaBAlt_Inv_main
-- name    : Formalism.MainNotions.LemmaBAlt.Inv_main
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T20:14:28.914145+00:00
-- url     : https://prove2.me/theorems/7004dc1a-1245-5c1d-b548-c2740680c4b9
-- title:
--   Lemma BAlt: Inv main
-- statement:
--   The Lemma BAlt construction uses the Inv main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ColStepFactor.lean#L190-L316
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ColStepFactor.lean#L190-L316

import Definitions.hex_0e.hex_b5.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ColumnKernelComponentsIntegral
import Definitions.hex_a6.hex_a3.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ColStepFactor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
variable (p : ℕ) [Fact p.Prime] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {N r K : ℕ}

theorem Formalism.MainNotions.LemmaBAlt.Inv_main [CharP (FF O) p] (S : UniformizedDVR p O) (LL : LiftLetters (Fin N))
    (mu : Fin (N + 1) → Fin (r + K) → ℤ) (c : ℤ) (hmono : Monotone LL.pos)
    (hposc : ∀ i j : Fin N, i < j → IsUsed mu c i → IsCostly mu c j → LL.pos i < LL.pos j)
    (HV : SgVanish LL mu c) (j : ℕ) (hj : j ≤ N) :
    ∀ s : ℤ, (∀ i : Fin N, i.val < j → IsUsed mu c i → LL.pos i ≤ s) → ∀ J, ∃ Y : MvPolynomial (Fin N × Fin (r + K)) O,
      ZZ p (yO S.w LL) LL.pos mu c j s J = C S.w ^ oS p LL.pos mu c j s * Y ∧
      MvPolynomial.map (IsLocalRing.residue O) Y = piS p O LL.pos s (SgW ℤ LL mu c j J) := by sorry
