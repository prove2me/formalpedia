-- Prove2me | Theorems.hex_a4.hex_83.Thm_Formalism_L2_Col_hi_sameAt_split
-- name    : Formalism.L2.Col.hi_sameAt_split
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T10:01:00.653254+00:00
-- url     : https://prove2.me/theorems/a483debc-527a-5520-b867-e9df6f15ad22
-- title:
--   Col: hi same At split
-- statement:
--   The Col construction uses the hi same At split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/HeckeInertComm.lean#L115-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/HeckeInertComm.lean#L115-L125

import Definitions.hex_63.hex_18.Def_Formalism_LocalToGlobal_Columns_HeckeInertSq
import Definitions.hex_98.hex_f3.Def_Formalism_LocalToGlobal_Columns_PathCountSymmetricHolds
import Definitions.hex_95.hex_1c.Def_Formalism_LocalToGlobal_Columns_HeckeInertComm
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
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}

theorem Formalism.L2.Col.hi_sameAt_split {P R : HeightOneSpectrum (𝓞 E)} (hRP : R ≠ P) (hRP' : R ≠ conjPrime₂ P) {i : ℕ}
    {N N' : Submodule (𝓞 E) (Sp E n)} (h : IsHeckeNbr P.asIdeal i N N') : SameAt R N N' := by sorry
