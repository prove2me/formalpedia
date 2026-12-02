-- Prove2me | Theorems.hex_bf.hex_62.Thm_UpperTheory_V_Fr_detsec
-- name    : UpperTheory.V.Fr.detsec
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T14:01:59.04185+00:00
-- url     : https://prove2.me/theorems/bf62bbdc-d489-560d-9fc6-1dfbcb2ec2b1
-- title:
--   Fr: detsec
-- statement:
--   The Fr construction uses the detsec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/FrobeniusSmoothVectors/Detsec.lean#L175-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/FrobeniusSmoothVectors/Detsec.lean#L175-L191

import Definitions.hex_f0.hex_a5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_Integral
import Definitions.hex_ec.hex_eb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_EnnrealVolumeRatioStepCancel
import Definitions.hex_3e.hex_ae.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_GDetps
import Definitions.hex_da.hex_6b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoMvps
import Definitions.hex_05.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoEvLow
import Definitions.hex_d7.hex_a3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoQuot
import Definitions.hex_32.hex_25.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoCaten
import Definitions.hex_77.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingIntegralClosure
import Definitions.hex_12.hex_fa.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_Detsec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Matrix UpperTheory.V.Alg UpperTheory.V.U3 UpperTheory.V.Fr

theorem UpperTheory.V.Fr.detsec :
    ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O] (a b g D : ℕ) (f : Fin b → MvPowerSeries (Fin a ⊕ Fin (g + 1)) O) (M : Matrix (Fin (g + 1)) (Fin (g + 1)) (MvPowerSeries (Fin a ⊕ Fin (g + 1)) O)), a = b + D → (∀ i, MvPowerSeries.constantCoeff (f i) ∈ maximalIdeal O) → (∀ i j, MvPowerSeries.constantCoeff (M i j) ∈ maximalIdeal O) → Chained (Ideal.span (Set.range f ∪ Set.range (M *ᵥ fun j => MvPowerSeries.X (.inr j)) ∪ {M.det})) D := by sorry
