-- Prove2me | Theorems.hex_4b.hex_75.Thm_Formalism_L2_Col_ne_conjPrime_symm
-- name    : Formalism.L2.Col.ne_conjPrime_symm
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T09:06:08.194158+00:00
-- url     : https://prove2.me/theorems/4b7599a2-3fed-5a3f-b1ba-06be89a6f586
-- title:
--   Col: ne conj Prime symm
-- statement:
--   The Col construction uses the ne conj Prime symm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/MemOfSmulMemOfAddEqOne.lean#L51-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/MemOfSmulMemOfAddEqOne.lean#L51-L52

import Definitions.hex_52.hex_a7.Def_Formalism_LocalToGlobal_Columns_CardFilterNeighboursEqPaths
import Definitions.hex_70.hex_19.Def_Formalism_LocalToGlobal_Columns_MemOfSmulMemOfAddEqOne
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
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory Module
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}

theorem Formalism.L2.Col.ne_conjPrime_symm {P Q : HeightOneSpectrum (𝓞 E)} (h : Q ≠ conjPrime₂ P) : P ≠ conjPrime₂ Q := by sorry
