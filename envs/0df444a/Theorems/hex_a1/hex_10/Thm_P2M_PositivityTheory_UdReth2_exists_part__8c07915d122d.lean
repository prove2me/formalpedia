-- Prove2me | Theorems.hex_a1.hex_10.Thm_P2M_PositivityTheory_UdReth2_exists_part__8c07915d122d
-- name    : P2M_PositivityTheory_UdReth2_exists_part__8c07915d122d
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T12:54:49.668364+00:00
-- url     : https://prove2.me/theorems/a110690c-c14a-575e-80bf-9c23cf401d2f
-- title:
--   P2 M Positivity Theory Ud Reth2 exists part  8c07915d122d: P2 M Positivity Theory Ud Reth2 exists part  8c07915d122d
-- statement:
--   The P2 M Positivity Theory Ud Reth2 exists part  8c07915d122d construction uses the P2 M Positivity Theory Ud Reth2 exists part  8c07915d122d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/UnitaryDualGL/TemperedEigenvalueNorms/UnitaryDualOfHyp.lean#L25-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/UnitaryDualGL/TemperedEigenvalueNorms/UnitaryDualOfHyp.lean#L25-L44

import Mathlib
import Definitions.hex_12.hex_74.Def_Formalism_SharpRestriction_LevelLetterCocycles_SphericalInertData
import Definitions.hex_1e.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSplitAtOfIsSplitPl
import Definitions.hex_87.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BaseChangeDefiniteOfCmDatumRecLaws
import Definitions.hex_76.hex_1f.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitaryDualGL_RecurrenceBaseChange_UnitaryDualOfHyp
import Definitions.hex_58.hex_2c.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitaryDualGL_TemperedEigenvalueNorms_RecSpehPRecT
import Definitions.hex_de.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmGaloisRepresentationCrystalline
import Definitions.hex_1a.hex_ed.Def_GroundTheory_PAdicHodge_AInfGalois
import Definitions.hex_ee.hex_f3.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitaryDualGL_TemperedEigenvalueNorms_UnitaryDualOfHyp
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_31.hex_a0.Thm_P2M_PositivityTheory_UdReth_exists_part__cf82a396da96
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host GlobalTheory.HeightCounting NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.FormDict GlobalTheory.DefiniteBC
noncomputable section
open PositivityTheory PositivityTheory.UdReth2
attribute [local instance] GlobalTheory.CuspRep.host_isCMField
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField

theorem P2M_PositivityTheory_UdReth2_exists_part__8c07915d122d {R : Ranks} {H : Host R} {what₂ : Rows.Data R} {N : NData R H what₂} {A : NAut N}
    {rc : RecMap A} (hMW : DiscreteSpectrum H.E) (hT : TempCsdP H.E) (hS : RecSpehP rc) (hC : CuspRead rc) {n : ℕ}
    (hn : 0 < n) {V : Submodule ℂ (Sm H.E n)} (hV : IsDiscrete V) (hc : IsCsdGL V)
    (m : (H.E →+* ℂ) → Multiset ℂ) (hm : ∀ τ, HasInfCharGL V τ (m τ)) (hnd : ∀ τ, (m τ).Nodup)
    (hg : ∃ g : ℂ, ∀ τ, ∀ z ∈ m τ, ∃ k : ℤ, z = g + k) :
    ∃ p : Part A.CG, 1 ≤ p.a ∧ 1 ≤ p.d ∧ A.csd p.π ∧ p.a * p.d = n ∧
      (∀ w σ, IsLocCompGL V w σ → GlobalTheory.SmGL.IsUnitarisable σ.ρ ∧ rc w n σ = spehLoc N A p w) ∧
      ∀ τ m, HasInfCharGL V τ m → m = spehInf p.d (A.infG p.π τ) := by sorry

alias «PositivityTheory».«UdReth2».«exists_part'» := P2M_PositivityTheory_UdReth2_exists_part__8c07915d122d
