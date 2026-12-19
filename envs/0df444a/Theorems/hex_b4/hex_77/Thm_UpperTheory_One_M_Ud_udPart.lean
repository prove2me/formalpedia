-- Prove2me | Theorems.hex_b4.hex_77.Thm_UpperTheory_One_M_Ud_udPart
-- name    : UpperTheory.One.M.Ud.udPart
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:31:48.547363+00:00
-- url     : https://prove2.me/theorems/b477fc29-cb8e-5d77-8a5d-36697aab75c4
-- title:
--   Ud: ud Part
-- statement:
--   The Ud construction uses the ud Part property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/UnitarySphericalFixing/SatakeParameters/UnitaryReadS.lean#L37-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/UnitarySphericalFixing/SatakeParameters/UnitaryReadS.lean#L37-L64

import Definitions.hex_44.hex_39.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_NarrowCondition
import Definitions.hex_43.hex_01.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BaseChangeDefiniteGeneralOfOld
import Definitions.hex_f1.hex_e4.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_InertFrames_InertB
import Definitions.hex_43.hex_49.Def_Development_AutomorphicArithmetic_Foundations_UnitarySphericalFixing_SatakeParameters_UnitaryReadS
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_85.hex_c8.Thm_PositivityTheory_Rg_Rs_Re_udPart
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_c8.hex_4a.Thm_UpperTheory_BaseChangeIdentities_udPart

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host GlobalTheory.HeightCounting NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.FormDict GlobalTheory.DefiniteBC
open PositivityTheory.Rg.BcN UpperTheory.BaseChangeIdentities UpperTheory.Zero.LLC GlobalTheory.PRep
open UpperTheory UpperTheory.One UpperTheory.One.M UpperTheory.One.M.Ud
attribute [local instance] GlobalTheory.CuspRep.host_isCMField
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField

theorem UpperTheory.One.M.Ud.udPart {R : Ranks} {H : Host R} {what₂ : Rows.Data R} {N : NData R H what₂} {A : NAut N}
    {rc : RecMap A} (hMW : DiscCsd H.E) (hT : PositivityTheory.UdReth2.TempCsdP H.E) (hS : PositivityTheory.UdReth2.RecSpehP rc) (hC : CuspReadG rc) {n : ℕ}
    (hn : 0 < n) {V : Submodule ℂ (Sm H.E n)} (hV : IsDiscrete V) (hc : CsdAsc V)
    (m : (H.E →+* ℂ) → Multiset ℂ) (hm : ∀ τ, HasInfCharGL V τ (m τ)) (hnd : ∀ τ, (m τ).Nodup)
    (hg : ∃ g : ℂ, ∀ τ, ∀ z ∈ m τ, ∃ k : ℤ, z = g + k)
    (hG : ∀ w : PlE H, ∃ σ', IsLocCompGL V w σ' ∧ Good (GlobalTheory.BCSupport.clsOf σ')) :
    ∃ p : Part A.CG, 1 ≤ p.a ∧ 1 ≤ p.d ∧ A.csd p.π ∧ p.a * p.d = n ∧
      (∀ w σ, IsLocCompGL V w σ → GlobalTheory.SmGL.IsUnitarisable σ.ρ ∧ rc w n σ = spehLoc N A p w) ∧
      ∀ τ m, HasInfCharGL V τ m → m = spehInf p.d (A.infG p.π τ) := by sorry
