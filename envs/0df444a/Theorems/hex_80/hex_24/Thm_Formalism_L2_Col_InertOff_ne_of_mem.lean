-- Prove2me | Theorems.hex_80.hex_24.Thm_Formalism_L2_Col_InertOff_ne_of_mem
-- name    : Formalism.L2.Col.InertOff.ne_of_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T09:06:32.854157+00:00
-- url     : https://prove2.me/theorems/8024495d-56b8-5d51-8f1b-d8d79a18eeae
-- title:
--   Inert Off: ne of mem
-- statement:
--   The Inert Off construction uses the ne of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/HeckeInertComm.lean#L354-L355
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/HeckeInertComm.lean#L354-L355

import Definitions.hex_63.hex_18.Def_Formalism_LocalToGlobal_Columns_HeckeInertSq
import Definitions.hex_98.hex_f3.Def_Formalism_LocalToGlobal_Columns_PathCountSymmetricHolds
import Definitions.hex_95.hex_1c.Def_Formalism_LocalToGlobal_Columns_HeckeInertComm
import Theorems.hex_f5.hex_eb.Thm_Formalism_L2_Col_SplitOff_ne_of_mem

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
variable {K : Type} [Field K] [NumberField K] [StarRing K]
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))} {S : GSD K}

theorem Formalism.L2.Col.InertOff.ne_of_mem {S0 : Set (HeightOneSpectrum (𝓞 E))} (P : InertOff S0) {R : HeightOneSpectrum (𝓞 E)}
    (h : R ∈ S0) : R ≠ P.1 := by sorry
