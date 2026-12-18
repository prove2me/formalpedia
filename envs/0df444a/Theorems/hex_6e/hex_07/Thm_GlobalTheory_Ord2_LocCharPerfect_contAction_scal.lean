-- Prove2me | Theorems.hex_6e.hex_07.Thm_GlobalTheory_Ord2_LocCharPerfect_contAction_scal
-- name    : GlobalTheory.Ord2.LocCharPerfect.contAction_scal
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T10:54:32.147652+00:00
-- url     : https://prove2.me/theorems/6e0723e3-8274-5b1d-b13b-a2a2aea46db0
-- title:
--   Loc Char Perfect: cont Action scal
-- statement:
--   The Loc Char Perfect construction uses the cont Action scal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CoboundaryOfOrthogonalDualCharacterModPrimePow.lean#L72-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CoboundaryOfOrthogonalDualCharacterModPrimePow.lean#L72-L79

import Mathlib
import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_6c.hex_73.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_SoDualGen
import Definitions.hex_f7.hex_cb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_SoAdicCont
import Definitions.hex_e3.hex_55.Def_ReciprocityTheory_Hypotheses_GalCoh
import Definitions.hex_cd.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoboundaryOfOrthogonalDualCharacterModPrimePow
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_a4.hex_57.Thm_Formalism_FourierDecayAlt_P_Qx8_Rep_scal
import Theorems.hex_50.hex_88.Thm_Formalism_InvariantFactorPaths_G7_C2_scal
import Theorems.hex_64.hex_7d.Thm_Formalism_MainNotions_LevelRaisingOperators_CommF_scal
import Theorems.hex_19.hex_97.Thm_Formalism_MainNotions_LevelRaisingOperators_Rep_scal
import Theorems.hex_dc.hex_f2.Thm_P2M_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SO_h___9262f4166c67
import Theorems.hex_10.hex_e6.Thm_PI_QnCovHatW_scal
import Theorems.hex_3e.hex_11.Thm_PI_UnitaryGroupMassFormula_QmBorderFull_Four_scal
import Theorems.hex_fe.hex_0d.Thm_ReciprocityTheory_ChartRestriction_DS_S7_InfKH_scal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.Ord2 GlobalTheory.Ord2.LocCharPerfect
open UpperTheory.V.X
variable {l : ℕ} [Fact l.Prime]
attribute [local instance] levZMod

theorem GlobalTheory.Ord2.LocCharPerfect.contAction_scal (c : Coef l) {Γ : Type} [Group Γ] [TopologicalSpace Γ] (θ' : Γ →* c.Oˣ)
    (hθ' : Continuous (fun g => ((θ' g : c.Oˣ) : c.O))) (n : ℕ) (h0 : ((l : c.O) ^ n) ≠ 0) :
    ContAction (scal c n θ') := by sorry
