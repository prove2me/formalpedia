-- Prove2me | Theorems.hex_98.hex_65.Thm_Formalism_L2_G_sec_val
-- name    : Formalism.L2.G.sec_val
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T14:38:06.754245+00:00
-- url     : https://prove2.me/theorems/98655481-a55c-53bb-82ff-e80bfd632676
-- title:
--   G: sec val
-- statement:
--   The G construction uses the sec val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/LevelGatherings/ComplSmulMapE.lean#L164-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/LevelGatherings/ComplSmulMapE.lean#L164-L166

import Definitions.hex_c9.hex_ee.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_IdemMulCompl
import Definitions.hex_d2.hex_0e.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_ComplSmulMapE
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
variable (F : Type) [Field F] [NumberField F] (E : Type) [Field E] [Algebra F E]
  {n : Type} [Fintype n] [DecidableEq n] (w : HeightOneSpectrum (𝓞 F))

theorem Formalism.L2.G.sec_val (X : GL n (E ⊗[F] w.adicCompletion F)) :
    (sec F E w X : Matrix n n (E ⊗[F] FiniteAdeleRing (𝓞 F) F)) =
      (1 - epsW F E w) • 1 + mapE F E w (X : Matrix n n (E ⊗[F] w.adicCompletion F)) := by sorry
