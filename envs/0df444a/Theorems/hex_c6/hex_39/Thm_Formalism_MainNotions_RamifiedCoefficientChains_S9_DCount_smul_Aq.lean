-- Prove2me | Theorems.hex_c6.hex_39.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_DCount_smul_Aq
-- name    : Formalism.MainNotions.RamifiedCoefficientChains.S9.DCount.smul_Aq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:36:11.346596+00:00
-- url     : https://prove2.me/theorems/c639d03e-674b-5817-9c70-ee646e6c3ebe
-- title:
--   DCount: smul Aq
-- statement:
--   The DCount construction uses the smul Aq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LengthNeTopOfSmul.lean#L108-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LengthNeTopOfSmul.lean#L108-L110

import Mathlib
import Definitions.hex_b7.hex_62.Def_Formalism_JumpKernelCokernel_LengthTheoremsWithEarlier
import Definitions.hex_1b.hex_7f.Def_Formalism_TruncatedSeriesCounting_EtaDeterminantPolynomialIdentities
import Definitions.hex_87.hex_19.Def_Formalism_SharpRestriction_LevelLetterCocycles_LengthNeTopOfSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.S9 Formalism.MainNotions.RamifiedCoefficientChains.S9.DCount
open Module PowerSeries
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
variable {R : Type} [AddCommGroup R] [Module O R]

theorem Formalism.MainNotions.RamifiedCoefficientChains.S9.DCount.smul_Aq (k : ℕ) (a : O) (y : Aq O k) :
    a • y = Ideal.Quotient.mk _ (C a) * y := by sorry
