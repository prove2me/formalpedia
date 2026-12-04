-- Prove2me | Theorems.hex_d1.hex_58.Thm_Formalism_L2_G_Pend_embLC_int
-- name    : Formalism.L2.G.Pend.embLC_int
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T11:35:38.363567+00:00
-- url     : https://prove2.me/theorems/d1588aec-5feb-5fe3-b894-1ebcf9dee940
-- title:
--   Pend: emb LC int
-- statement:
--   The Pend construction uses the emb LC int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/WittEmbeddingsCompatible.lean#L151-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/WittEmbeddingsCompatible.lean#L151-L152

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_51.hex_47.Def_Formalism_LocalToGlobal_GroupLattices_PerfectRings_ICIntCp
import Definitions.hex_09.hex_b3.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_WittEmbeddingsCompatible
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem
variable (p : ℕ) [hp : Fact p.Prime]
variable {p}
variable {n : ℕ} (f : K0 p →+* ℂ_[p]) (hf : ∀ x : WW p, ‖f (algebraMap (WW p) (K0 p) x)‖ ≤ 1)
  (L : IntermediateField (KO p n) (Om p n)) [FiniteDimensional (KO p n) L]
include hf

theorem Formalism.L2.G.Pend.embLC_int (x : OL p n L) : ‖embLC f L (algebraMap (OL p n L) L x)‖ ≤ 1 := by sorry
