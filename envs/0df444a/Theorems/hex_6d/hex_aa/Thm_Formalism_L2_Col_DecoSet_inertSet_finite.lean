-- Prove2me | Theorems.hex_6d.hex_aa.Thm_Formalism_L2_Col_DecoSet_inertSet_finite
-- name    : Formalism.L2.Col.DecoSet.inertSet_finite
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T09:29:56.149922+00:00
-- url     : https://prove2.me/theorems/6daa4f46-2cd5-5696-b697-5583b6e8f248
-- title:
--   Deco Set: inert Set finite
-- statement:
--   The Deco Set construction uses the inert Set finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/HeckeInertLemmas.lean#L15-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/HeckeInertLemmas.lean#L15-L41

import Definitions.hex_72.hex_ce.Def_Formalism_LocalToGlobal_Columns_HeckeInert
import Definitions.hex_5c.hex_f4.Def_Formalism_LocalToGlobal_Columns_GSetLemmas
import Definitions.hex_d2.hex_fc.Def_Formalism_LocalToGlobal_Columns_UnipotentRightActionFunctionsW
import Definitions.hex_7a.hex_64.Def_Formalism_LocalToGlobal_Columns_HeckeInertLemmas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory Module Pointwise
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 E))}

theorem Formalism.L2.Col.DecoSet.inertSet_finite {P : Ideal (𝓞 E)} (hP : P ≠ ⊥) (s : List ℕ) (d : DecoSet E n ST SG) :
    (d.inertSet P s).Finite := by sorry
