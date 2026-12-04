-- Prove2me | Theorems.hex_da.hex_3b.Thm_P2M_PositivityTheory_Pf1_CLGD_WdRestrict_IsFSS___eq_cb5e6de1b1b6
-- name    : P2M_PositivityTheory_Pf1_CLGD_WdRestrict_IsFSS___eq_cb5e6de1b1b6
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T05:42:09.542004+00:00
-- url     : https://prove2.me/theorems/da3bbfd7-4127-532f-b418-44eb635e66ac
-- title:
--   P2 M Positivity Theory Pf1 CLGD Wd Restrict Is FSS   eq cb5e6de1b1b6: P2 M Positivity Theory Pf1 CLGD Wd Restrict Is FSS   eq cb5e6de1b1b6
-- statement:
--   The P2 M Positivity Theory Pf1 CLGD Wd Restrict Is FSS   eq cb5e6de1b1b6 construction uses the P2 M Positivity Theory Pf1 CLGD Wd Restrict Is FSS   eq cb5e6de1b1b6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/LocalGlobalCompatibility/WdRestrict.lean#L160-L192
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/LocalGlobalCompatibility/WdRestrict.lean#L160-L192

import Mathlib
import Definitions.hex_f7.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FiniteDimensionalWdSpace
import Definitions.hex_18.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WdParameterMonodromyZeroIffPotentiallyCrystallin
import Definitions.hex_e0.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalFilDR
import Definitions.hex_d0.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsPotentiallySemistableCoefficientFieldEnlarge
import Definitions.hex_20.hex_21.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CharpolyWeilDelignePotSemistableEnlargeCoefficie
import Definitions.hex_16.hex_92.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_WdRestrict
import Theorems.hex_fe.hex_bf.Thm_P2M_GlobalTheory_WeilDeligne_IsFrobSS___eq_3816617a1527

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Polynomial TensorProduct Module
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.WeilDeligne GlobalTheory.Pst
open scoped Pointwise Topology
open PositivityTheory PositivityTheory.Pf1 PositivityTheory.Pf1.CLGD PositivityTheory.Pf1.CLGD.WdRestrict
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}
  {W W' : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  [AddCommGroup W'] [Module ℂ W'] [FiniteDimensional ℂ W']

theorem P2M_PositivityTheory_Pf1_CLGD_WdRestrict_IsFSS___eq_cb5e6de1b1b6 {ρ : Representation ℂ ↥(Weil h) W} {N : End ℂ W} {a b : WDRep h W}
    (ha : IsFSS ρ N a) (hb : IsFSS ρ N b) : a.ρ = b.ρ := by sorry

alias «PositivityTheory».«Pf1».«CLGD».«WdRestrict».«IsFSS».«ρ_eq» := P2M_PositivityTheory_Pf1_CLGD_WdRestrict_IsFSS___eq_cb5e6de1b1b6
