-- Prove2me | Theorems.hex_b2.hex_f2.Thm_Formalism_L2_PairingIndexBounds_Rec_mem_cQ
-- name    : Formalism.L2.PairingIndexBounds.Rec.mem_cQ
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T13:01:52.829385+00:00
-- url     : https://prove2.me/theorems/b2f2a3be-f55d-5526-8f55-b775a68a55dc
-- title:
--   Rec: mem c Q
-- statement:
--   The Rec construction uses the mem c Q property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/HalvesRecursion/BoundedHalfModels/SplitElementExistsHolds.lean#L101-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/HalvesRecursion/BoundedHalfModels/SplitElementExistsHolds.lean#L101-L102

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

theorem Formalism.L2.PairingIndexBounds.Rec.mem_cQ (D : D7) (Q : HeightOneSpectrum (𝓞 D.host.E)) (x : 𝓞 D.host.E) :
    x ∈ (cQ D Q).asIdeal ↔ cO D x ∈ Q.asIdeal := by sorry
