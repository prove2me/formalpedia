-- Prove2me | Theorems.hex_b3.hex_02.Thm_Formalism_L2_Col_twApply_coordE
-- name    : Formalism.L2.Col.twApply_coordE
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T06:43:34.987681+00:00
-- url     : https://prove2.me/theorems/b3021592-1712-5425-aced-622d5ea36fc9
-- title:
--   Col: tw Apply coord E
-- statement:
--   The Col construction uses the tw Apply coord E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTwPsi.lean#L323-L325
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTwPsi.lean#L323-L325

import Definitions.hex_97.hex_e2.Def_Formalism_LocalToGlobal_Columns_ChainTwOk
import Definitions.hex_07.hex_42.Def_Formalism_LocalToGlobal_Columns_ChainTwPsi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {X : Fields} {Pr : Primes X} {R : Ranks}

theorem Formalism.L2.Col.twApply_coordE {E : Type} [Field E] {N : ℕ} (f : Sp E N ≃ₗ[E] Sp E N) (v : Sp E N) (l : Fin N) :
    f v l = ∑ s, v s * f (twE s) l := by sorry
