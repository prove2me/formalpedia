-- Prove2me | Theorems.hex_76.hex_b4.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_DCount_torsionFree_sat
-- name    : Formalism.MainNotions.RamifiedCoefficientChains.S9.DCount.torsionFree_sat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:35:47.060482+00:00
-- url     : https://prove2.me/theorems/76b46235-5212-5616-ab30-9bea8474476d
-- title:
--   DCount: torsion Free sat
-- statement:
--   The DCount construction uses the torsion Free sat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LengthNeTopOfSmul.lean#L70-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LengthNeTopOfSmul.lean#L70-L86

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

theorem Formalism.MainNotions.RamifiedCoefficientChains.S9.DCount.torsionFree_sat {R : Type} [AddCommGroup R] [Module O R] (l : O)
    (hl : l ∈ IsLocalRing.maximalIdeal O) (R' : Submodule O R) :
    Module.IsTorsionFree O (R ⧸ satL l R') := by sorry
