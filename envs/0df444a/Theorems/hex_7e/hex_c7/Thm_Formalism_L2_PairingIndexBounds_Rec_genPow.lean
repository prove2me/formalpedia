-- Prove2me | Theorems.hex_7e.hex_c7.Thm_Formalism_L2_PairingIndexBounds_Rec_genPow
-- name    : Formalism.L2.PairingIndexBounds.Rec.genPow
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T18:29:35.486149+00:00
-- url     : https://prove2.me/theorems/7ec7e8a5-dbde-5cab-ac7d-3f99c0a68db5
-- title:
--   Rec: gen Pow
-- statement:
--   The Rec construction uses the gen Pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/HalvesRecursion/BoundedHalfModels/SplitElementExistsHolds.lean#L63-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/HalvesRecursion/BoundedHalfModels/SplitElementExistsHolds.lean#L63-L86

import Definitions.hex_38.hex_70.Def_Formalism_LocalToGlobal_PairingIndexBounds_HalvesRecursion_BoundedHalfModels_Assemble
import Definitions.hex_53.hex_5d.Def_Formalism_LocalToGlobal_PairingIndexBounds_HalvesRecursion_BoundedHalfModels_SplitElementExistsHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped nonZeroDivisors
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Rec
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta Formalism.L2.PairingIndexBounds.Mv Formalism.L2.Th1.H Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity

theorem Formalism.L2.PairingIndexBounds.Rec.genPow (D : D7) (Q : HeightOneSpectrum (𝓞 D.host.E)) :
    ∃ x : 𝓞 D.host.E, x ≠ 0 ∧ x ∈ Q.asIdeal ∧ ∀ M : Ideal (𝓞 D.host.E), M.IsPrime → x ∈ M → Q.asIdeal = M := by sorry
