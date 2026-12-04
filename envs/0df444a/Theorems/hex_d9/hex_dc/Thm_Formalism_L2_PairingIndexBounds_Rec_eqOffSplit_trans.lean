-- Prove2me | Theorems.hex_d9.hex_dc.Thm_Formalism_L2_PairingIndexBounds_Rec_eqOffSplit_trans
-- name    : Formalism.L2.PairingIndexBounds.Rec.eqOffSplit_trans
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T20:28:23.272637+00:00
-- url     : https://prove2.me/theorems/d9dcbd43-ca0c-5384-a2d1-6c6bd0c0b9e7
-- title:
--   Rec: eq Off Split trans
-- statement:
--   The Rec construction uses the eq Off Split trans property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/HalvesRecursion/BoundedHalfModels/MovesComposeOfParts.lean#L10-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/HalvesRecursion/BoundedHalfModels/MovesComposeOfParts.lean#L10-L19

import Definitions.hex_53.hex_5d.Def_Formalism_LocalToGlobal_PairingIndexBounds_HalvesRecursion_BoundedHalfModels_SplitElementExistsHolds
import Definitions.hex_76.hex_62.Def_Formalism_LocalToGlobal_PairingIndexBounds_HalvesRecursion_ModelXiAll
import Definitions.hex_26.hex_ed.Def_Formalism_LocalToGlobal_PairingIndexBounds_HalvesRecursion_BoundedHalfModels_MovesComposeOfParts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Rec
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta Formalism.L2.PairingIndexBounds.Mv Formalism.L2.Th1.H Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity

theorem Formalism.L2.PairingIndexBounds.Rec.eqOffSplit_trans (D : D7) {N : ℕ} {L₁ L₂ L₃ : Submodule (𝓞 D.host.E) (Fin N → D.host.E)}
    (h₁ : EqOffSplit D L₁ L₂) (h₂ : EqOffSplit D L₂ L₃) : EqOffSplit D L₁ L₃ := by sorry
