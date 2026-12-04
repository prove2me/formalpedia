-- Prove2me | Theorems.hex_c6.hex_bf.Thm_Formalism_L2_Col_heckeCommAll_of_same
-- name    : Formalism.L2.Col.heckeCommAll_of_same
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T09:59:52.777348+00:00
-- url     : https://prove2.me/theorems/c6bf4308-e140-54d0-b4be-77c680921379
-- title:
--   Col: hecke Comm All of same
-- statement:
--   The Col construction uses the hecke Comm All of same property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/HeckeInertComm.lean#L393-L415
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/HeckeInertComm.lean#L393-L415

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

theorem Formalism.L2.Col.heckeCommAll_of_same (c : DecoPts S E n ST SG) (S0 : Set (HeightOneSpectrum (𝓞 E)))
    (hsame : ∀ (P : LevOffI ST SG S0) (s t : List ℕ), Commute (heckeFamI c S0 (P, s)) (heckeFamI c S0 (P, t))) :
    HeckeCommAll c S0 := by sorry
