-- Prove2me | Theorems.hex_9d.hex_c6.Thm_SheetDecomposition_minor_mul
-- name    : SheetDecomposition.minor_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T15:18:15.653079+00:00
-- url     : https://prove2.me/theorems/9dc6291c-d3b1-5397-9291-a2655e1f1343
-- title:
--   Sheet Decomposition: minor mul
-- statement:
--   The Sheet Decomposition construction uses the minor mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/DegPushFibLinkA.lean#L166-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/DegPushFibLinkA.lean#L166-L187

import Definitions.hex_d3.hex_02.Def_Development_WeilBound_CoreStatements_VolumeEquality_DegPushDefs
import Definitions.hex_e4.hex_8c.Def_Development_WeilBound_CoreStatements_VolumeEquality_DegPushFibLinkA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open SheetDecomposition
open GlobalTheory.CompanionTheory.Ar
variable {Ω₃ : Type} [Field Ω₃] (O : ValuationSubring Ω₃)

theorem SheetDecomposition.minor_mul {r : ℕ} (u B : Matrix (Fin r) (Fin r) Ω₃) (hB : ∀ m' m : Fin r, (m : ℕ) + 1 ≤ m' → B m' m = 0) (m : Fin r)
    (I : Fin (m + 1) → Fin r) :
    (Matrix.of fun a b : Fin (m + 1) => (u * B) (I a) (Fin.castLE m.2 b)).det =
      (∏ m' ∈ Finset.Iic m, B m' m') * (Matrix.of fun a b : Fin (m + 1) => u (I a) (Fin.castLE m.2 b)).det := by sorry
