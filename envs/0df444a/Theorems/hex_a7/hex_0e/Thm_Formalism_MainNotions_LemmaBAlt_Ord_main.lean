-- Prove2me | Theorems.hex_a7.hex_0e.Thm_Formalism_MainNotions_LemmaBAlt_Ord_main
-- name    : Formalism.MainNotions.LemmaBAlt.Ord_main
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T20:14:38.17237+00:00
-- url     : https://prove2.me/theorems/a70e6ae8-fd2e-59ed-8a43-a94afa4de699
-- title:
--   Lemma BAlt: Ord main
-- statement:
--   The Lemma BAlt construction uses the Ord main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/NmHContrPos.lean#L182-L275
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/NmHContrPos.lean#L182-L275

import Definitions.hex_ca.hex_a3.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ColOKOfPath
import Definitions.hex_cb.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_NmHContrPos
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
variable {N r K : ℕ}

theorem Formalism.MainNotions.LemmaBAlt.Ord_main (p : ℕ) (hp0 : p ≠ 0) {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (w : O)
    (LL : LiftLetters (Fin N)) (mu : Fin (N + 1) → Fin (r + K) → ℤ) (c : ℤ) (H : ColOK LL mu c)
    (hmono : Monotone LL.pos)
    (hposc : ∀ i j : Fin N, i < j → IsUsed mu c i → IsCostly mu c j → LL.pos i < LL.pos j)
    (ζ : Fin N → Fin (r + K) → MvPolynomial (Fin N × Fin (r + K)) O)
    (ts : TS p (C w) c mu LL.pos ζ (yO w LL)) (j : ℕ) (hj : j ≤ N) :
    ∀ s : ℤ, (∀ i : Fin N, i.val < j → IsUsed mu c i → LL.pos i ≤ s) → ∀ J,
      C w ^ oS p LL.pos mu c j s ∣ ts.T s (ZZ p ζ LL.pos mu c j s) J ∧
      (¬ NmH c (colH (mu ⟨j, by omega⟩) c) J →
        C w ^ (oS p LL.pos mu c j s + 1) ∣ ts.T s (ZZ p ζ LL.pos mu c j s) J) := by sorry
