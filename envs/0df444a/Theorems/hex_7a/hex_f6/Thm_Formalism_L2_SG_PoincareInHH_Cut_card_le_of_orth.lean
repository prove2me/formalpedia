-- Prove2me | Theorems.hex_7a.hex_f6.Thm_Formalism_L2_SG_PoincareInHH_Cut_card_le_of_orth
-- name    : Formalism.L2.SG.PoincareInHH.Cut.card_le_of_orth
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T18:40:42.784343+00:00
-- url     : https://prove2.me/theorems/7af6fd8a-5517-55f6-8639-e85ca5c5af25
-- title:
--   Cut: card le of orth
-- statement:
--   The Cut construction uses the card le of orth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/InHHDef.lean#L48-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/InHHDef.lean#L48-L111

import Mathlib
import Definitions.hex_34.hex_33.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHAlg
import Definitions.hex_74.hex_1b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHDef
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
open scoped InnerProductSpace ComplexConjugate
open Matrix Finset
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.PoincareInHH Formalism.L2.SG.PoincareInHH.Cut
variable {n : ℕ}

theorem Formalism.L2.SG.PoincareInHH.Cut.card_le_of_orth (ε : Fin n → Bool) (q : ℕ) (w : Fin (q + 1) → Fin n → ℂ)
    (horth : ∀ j k, j ≠ k → hJ ε (w j) (w k) = 0) (hneg : ∀ j : Fin (q + 1), j ≠ Fin.last q → (hJ ε (w j) (w j)).re < 0)
    (hlast : (hJ ε (w (Fin.last q)) (w (Fin.last q))).re ≤ 0) (hne : w (Fin.last q) ≠ 0) :
    q + 1 ≤ (univ.filter fun i => ε i = false).card := by sorry
