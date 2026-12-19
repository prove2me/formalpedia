-- Prove2me | Theorems.hex_95.hex_62.Thm_UpperTheory_V_Pr_modularity_linked_ends
-- name    : UpperTheory.V.Pr.modularity_linked_ends
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-19T03:10:33.86887+00:00
-- url     : https://prove2.me/theorems/95623560-a682-5c73-9c81-77ef7981a4d6
-- title:
--   Pr: modularity linked ends
-- statement:
--   The Pr construction uses the modularity linked ends property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/ThresholdArguments/DenseThresholdCases/PrLinkedEnd.lean#L22-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/ThresholdArguments/DenseThresholdCases/PrLinkedEnd.lean#L22-L42

import Definitions.hex_bf.hex_30.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ThresholdArguments_DenseThresholdCases_DiscreteSeriesCoefficientsCuspidal
import Definitions.hex_06.hex_3a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_CoefIs
import Definitions.hex_ba.hex_37.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_CoefEx
import Definitions.hex_d4.hex_92.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_ValIntLe
import Definitions.hex_26.hex_49.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_CRealEx
import Definitions.hex_66.hex_c0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_OrbitCount
import Definitions.hex_ae.hex_24.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_EveryPointSatisfiesFrameConditionAlt
import Definitions.hex_54.hex_fa.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_SeedPtOf
import Definitions.hex_35.hex_2f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_AutPtOf
import Definitions.hex_8b.hex_c0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_FinPtDown
import Definitions.hex_48.hex_3e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_DimOf
import Definitions.hex_70.hex_4e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_AbsMain
import Definitions.hex_d7.hex_4a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ThresholdArguments_DenseThresholdCases_PointTheoremBaseObject
import Definitions.hex_66.hex_6d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ThresholdArguments_DenseThresholdCases_ArithmeticPointClassicality
import Definitions.hex_5f.hex_12.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ThresholdArguments_DenseThresholdCases_PrLinkedEnd
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 200000
open NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.GalOfCusp IsLocalRing UpperTheory.V.HV UpperTheory.V.U3 UpperTheory.V.Base UpperTheory.V.Af
open UpperTheory UpperTheory.V UpperTheory.V.Pr

theorem UpperTheory.V.Pr.modularity_linked_ends (hMod : _root_.UpperTheory.V.W.ModUAlt) (hLam : W.LamEx)
    {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {l : ℕ} [Fact l.Prime] (ι : Qbar l ≃+* ℂ) {c : Coef l}
    [CharP (ResidueField c.O) l] {N : ℕ} [NeZero N] {e : ℕ} {ψ : DirichletCharacter c.O N}
    {η : G ℚ Ω →* ℤˣ} {σ g₁ : G ℚ Ω} {B : ValuationSubring Ω} {M : ℕ} (H : LinkHyp c N e η σ B M)
    {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra L Ω] [IsAlgClosure L Ω] {Φ : Fr.Frame l (ResidueField c.O)}
    {k : GalLink η (Chr.Psi l e (Chr.dirG ℚ Ω ψ)) σ g₁ B M L Φ} (v : Φ.V)
    {c₁ : Coef l} [Fr.IsCoef l c₁.O] {f : ResidueField c.O →+* ResidueField c₁.O} {n : ℕ}
    {ka : G L Ω →* (Qbar l)ˣ} (R : CReal k c₁ f n ka) (hL : W.Large L c₁)
    (hs : ∀ J, R.B₀.PointTheoremBaseObject ι J → R.T.IdealSpecializationPoint J) :
    ∃ J : Ideal R.T.B.B, R.T.ModIn J ∧ R.B₀.arithmeticPointClassicalityDense ι J := by sorry
