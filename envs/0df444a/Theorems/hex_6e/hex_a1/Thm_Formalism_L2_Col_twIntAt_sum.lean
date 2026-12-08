-- Prove2me | Theorems.hex_6e.hex_a1.Thm_Formalism_L2_Col_twIntAt_sum
-- name    : Formalism.L2.Col.twIntAt_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T06:44:48.844326+00:00
-- url     : https://prove2.me/theorems/6ea1adcd-7846-57fc-bf76-0af034727a3e
-- title:
--   Col: tw Int At sum
-- statement:
--   The Col construction uses the tw Int At sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTwPsi.lean#L238-L240
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTwPsi.lean#L238-L240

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

theorem Formalism.L2.Col.twIntAt_sum {E : Type} [Field E] [NumberField E] {P : HeightOneSpectrum (𝓞 E)} {N : ℕ} (f : Fin N → E)
    (h : ∀ s, IntAt P (f s)) : IntAt P (∑ s, f s) := by sorry
