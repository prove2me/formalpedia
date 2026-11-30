-- Prove2me | Theorems.hex_9b.hex_13.Thm_Formalism_L2_G_epsP_off
-- name    : Formalism.L2.G.epsP_off
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T14:35:40.374335+00:00
-- url     : https://prove2.me/theorems/9b13809b-4197-43d6-9713-fe896b61cabb
-- title:
--   G: eps P off
-- statement:
--   The G construction uses the eps P off property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/LevelGatherings/IdemMulCompl.lean#L119-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/LevelGatherings/IdemMulCompl.lean#L119-L121

import Definitions.hex_83.hex_ad.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_FiniteClassSetOfLe
import Definitions.hex_c9.hex_ee.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_IdemMulCompl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Matrix Formalism.UG Formalism.MainNotions.G
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.G
variable (F : Type) [Field F] [NumberField F] (p : ℕ)
variable (E : Type) [Field E] [Algebra F E]

theorem Formalism.L2.G.epsP_off (v : HeightOneSpectrum (𝓞 F)) (h : ((p : ℕ) : 𝓞 F) ∉ v.asIdeal) :
    prV (E := E) v (epsP F p E) = 0 := by sorry
