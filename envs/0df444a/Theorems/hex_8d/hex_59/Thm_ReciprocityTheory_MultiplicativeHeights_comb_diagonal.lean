-- Prove2me | Theorems.hex_8d.hex_59.Thm_ReciprocityTheory_MultiplicativeHeights_comb_diagonal
-- name    : ReciprocityTheory.MultiplicativeHeights.comb_diagonal
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T17:13:26.495076+00:00
-- url     : https://prove2.me/theorems/8d595dd4-6385-4868-bc3e-9be6c9bac83f
-- title:
--   Multiplicative Heights: comb diagonal
-- statement:
--   The Multiplicative Heights construction uses the comb diagonal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/SemistableReduction/SemiDegBB.lean#L62-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/SemistableReduction/SemiDegBB.lean#L62-L65

import Definitions.hex_c5.hex_fe.Def_ReciprocityTheory_SemistableReduction_SemiDegBA
import Definitions.hex_33.hex_81.Def_ReciprocityTheory_SemistableReduction_SemiDegBB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.MultiplicativeHeights
open Matrix NumberField

theorem ReciprocityTheory.MultiplicativeHeights.comb_diagonal {K : Type} [Field K] [NumberField K] {r k : ℕ} (v : Fin k → Fin r → K)
    (D : 𝓞 K) : (fun j => ∑ i, Matrix.diagonal (fun _ : Fin k => D) i j • v i) = fun j => D • v j := by sorry
