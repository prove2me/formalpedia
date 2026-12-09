-- Prove2me | Theorems.hex_64.hex_c5.Thm_Formalism_L2_Col_twDig_spec
-- name    : Formalism.L2.Col.twDig_spec
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-08T06:43:40.233059+00:00
-- url     : https://prove2.me/theorems/64c588c3-abb3-5f8d-8e56-683c5120c42b
-- title:
--   Col: tw Dig spec
-- statement:
--   The Col construction uses the tw Dig spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTwPsi.lean#L339-L344
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTwPsi.lean#L339-L344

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

theorem Formalism.L2.Col.twDig_spec {P : HeightOneSpectrum (𝓞 X.E)} (hq : (qOf P).Prime) (hu : ((qOf P : ℕ) : 𝓞 X.E) ∉ P.asIdeal ^ 2) (N : ℕ)
    {y : X.E} (hy : IntAt P y) : IntAt P ((y - twDig P N y) / (qOf P : X.E) ^ N) := by sorry
