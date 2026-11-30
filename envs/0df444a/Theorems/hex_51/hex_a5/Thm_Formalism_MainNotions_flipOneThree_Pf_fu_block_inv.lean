-- Prove2me | Theorems.hex_51.hex_a5.Thm_Formalism_MainNotions_flipOneThree_Pf_fu_block_inv
-- name    : Formalism.MainNotions.flipOneThree.Pf.fu_block_inv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T21:00:00.189183+00:00
-- url     : https://prove2.me/theorems/51a55e2f-b0e4-5ed4-b93e-d128fc9d3a2a
-- title:
--   Pf: fu block inv
-- statement:
--   The Pf construction uses the fu block inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/InvariantSectionsTransportGL.lean#L126-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/InvariantSectionsTransportGL.lean#L126-L137

import Definitions.hex_26.hex_2f.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_EdgeIndep
import Definitions.hex_dc.hex_8e.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_InvariantSectionsTransportGL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.LatticeSystems Formalism.GradedWeylDivisibility MvPolynomial
variable {Kf : Type} [Field Kf] {n' m : ℕ}

theorem Formalism.MainNotions.flipOneThree.Pf.fu_block_inv {k n : ℕ} (A B : Fin n' → Matrix (Fin k) (Fin k) Kf) (h : ∀ s, B s * A s = 1)
    (P : MvPolynomial (Fin n' × (Fin k × Fin n)) Kf) : blockAct Kf A (blockAct Kf B P) = P := by sorry
