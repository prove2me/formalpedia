-- Prove2me | Theorems.hex_49.hex_2d.Thm_UpperTheory_GalN_V_adm2B_rhoK_of_typeII_of_modular_extensions
-- name    : UpperTheory.GalN.V.adm2B_rhoK_of_typeII_of_modular_extensions
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-19T02:33:44.321717+00:00
-- url     : https://prove2.me/theorems/492da391-ca99-5602-9944-9af6519e9a14
-- title:
--   V: adm2 B rho K of type II of modular extensions
-- statement:
--   The V construction uses the adm2 B rho K of type II of modular extensions property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/ThresholdArguments/DenseThresholdCases/AdmissibleOfTypeII.lean#L13-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/ThresholdArguments/DenseThresholdCases/AdmissibleOfTypeII.lean#L13-L128

import Definitions.hex_bf.hex_30.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ThresholdArguments_DenseThresholdCases_DiscreteSeriesCoefficientsCuspidal
import Definitions.hex_92.hex_62.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_AdmissibleOfTypeII
import Definitions.hex_93.hex_11.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_AutomorphyLifting_AutomorphyDescent_AutNewformW
import Definitions.hex_e8.hex_e5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ThresholdArguments_DenseThresholdCases_AdmissibleOfTypeII
import Theorems.hex_d0.hex_9b.Thm_Formalism_L2_SG_Pf_DualFormInverse_exists_two
import Theorems.hex_2f.hex_ce.Thm_GlobalTheory_IndefiniteRowSideFullHecke_BlockJumpCount_blockJumps_at_mult
import Theorems.hex_e1.hex_0c.Thm_GlobalTheory_UT_TwistCompare_exists_two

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
open UpperTheory.GalN.V
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.GalOfCusp Matrix IsLocalRing
open UpperTheory.V UpperTheory.V.Base UpperTheory.V.HV UpperTheory.V.Alg UpperTheory.V.U3

theorem UpperTheory.GalN.V.adm2B_rhoK_of_typeII_of_modular_extensions :
    CohInp → ∀ {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {K : Type} [Field K] [NumberField K] [Algebra K Ω]
      {l : ℕ} [Fact l.Prime] {c : Coef l} {N : ℕ} [NeZero N] {e : ℕ} {ψ : DirichletCharacter c.O N} (D : Dat Ω K c e ψ) {U : D.ULoc} {g₁ : G ℚ Ω}, D.Marked g₁ → ∀ {r : G ℚ Ω →* GG 3 (PadicAlgCl l)} (h : D.IsPt U g₁ r), ∀ (ι : Qbar l ≃+* ℂ),
      TypeII D.η r → (∀ W : G ℚ Ω →* GL (Fin 2) (PadicAlgCl l), D.IsExt r W → _root_.UpperTheory.V.Z.Win.Dn.IsModularA D ι W) →
      _root_.UpperTheory.V.Z.Win.Dn.Adm2B ι e (N * (discr K).natAbs) (D.rhoK r h.mult) := by sorry
