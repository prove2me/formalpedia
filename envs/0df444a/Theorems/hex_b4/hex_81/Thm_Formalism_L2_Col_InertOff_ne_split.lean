-- Prove2me | Theorems.hex_b4.hex_81.Thm_Formalism_L2_Col_InertOff_ne_split
-- name    : Formalism.L2.Col.InertOff.ne_split
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T09:59:48.663154+00:00
-- url     : https://prove2.me/theorems/b4818a00-2172-5562-8209-f6f09c925136
-- title:
--   Inert Off: ne split
-- statement:
--   The Inert Off construction uses the ne split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/HeckeInertComm.lean#L357-L391
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/HeckeInertComm.lean#L357-L391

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
variable {K : Type} [Field K] [NumberField K] [StarRing K]
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))} {S : GSD K}

theorem Formalism.L2.Col.InertOff.ne_split {S0 S1 : Set (HeightOneSpectrum (𝓞 E))} (P : InertOff S0) (Q : SplitOff S1) :
    P.1 ≠ Q.1 ∧ P.1 ≠ conjPrime₂ Q.1 := by sorry
