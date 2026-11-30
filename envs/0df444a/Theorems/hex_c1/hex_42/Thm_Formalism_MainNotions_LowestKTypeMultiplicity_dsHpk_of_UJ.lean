-- Prove2me | Theorems.hex_c1.hex_42.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_dsHpk_of_UJ
-- name    : Formalism.MainNotions.LowestKTypeMultiplicity.dsHpk_of_UJ
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T20:28:11.427275+00:00
-- url     : https://prove2.me/theorems/c14291a3-7fb0-53d4-bf3b-e78b83799125
-- title:
--   Lowest KType Multiplicity: ds Hpk of UJ
-- statement:
--   The Lowest KType Multiplicity construction uses the ds Hpk of UJ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/LowestKTypeMultiplicity.lean#L1637-L1650
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/LowestKTypeMultiplicity.lean#L1637-L1650

import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_2b.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSchur
import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_5e.hex_fa.Def_Formalism_FormalDegreeBessel_FinalBF
import Definitions.hex_23.hex_0b.Def_Formalism_FormalDegreeBessel_FinalDS
import Definitions.hex_e4.hex_89.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CompactHaarRightInvariantInst
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_58.hex_7a.Def_Formalism_FlagUnipotentLattices_AlgebraicIdentityHigherDegree
import Definitions.hex_f9.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LowestKTypeMultiplicity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ContDiff
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LowestKTypeMultiplicity
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.BesselShellMomentBounds
attribute [instance] DSPk.i1 DSPk.i2 DSPk.i3

theorem Formalism.MainNotions.LowestKTypeMultiplicity.dsHpk_of_UJ {k r : ℕ} {ε : Fin (2 * r + k + 1) → Bool} {μ : Fin (2 * r + k + 1) → ℝ} {P : Mx k r}
    (hP : IsCayleyU k r ε P) {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {σ' : Mx k r → (H →L[ℂ] H)} (h : IsDS ε μ σ') : IsDSHpk k r ε μ (fun g => σ' (P * g * P⁻¹)) := by sorry
