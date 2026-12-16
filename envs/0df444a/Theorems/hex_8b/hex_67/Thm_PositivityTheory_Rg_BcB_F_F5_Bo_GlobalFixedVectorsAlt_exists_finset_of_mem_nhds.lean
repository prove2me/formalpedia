-- Prove2me | Theorems.hex_8b.hex_67.Thm_PositivityTheory_Rg_BcB_F_F5_Bo_GlobalFixedVectorsAlt_exists_finset_of_mem_nhds
-- name    : PositivityTheory.Rg.BcB.F.F5.Bo.GlobalFixedVectorsAlt.exists_finset_of_mem_nhds
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-15T22:39:22.454355+00:00
-- url     : https://prove2.me/theorems/8b674913-1518-5c66-a766-d46d6b1f88b0
-- title:
--   Global Fixed Vectors Alt: exists finset of mem nhds
-- statement:
--   The Global Fixed Vectors Alt construction uses the exists finset of mem nhds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/FiniteDiscreteFamilies/LocalCompatibilityGL/GlobFix.lean#L44-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/FiniteDiscreteFamilies/LocalCompatibilityGL/GlobFix.lean#L44-L79

import Definitions.hex_32.hex_13.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_FiniteDiscreteFamilies_LocalCompatibilityGL_FinDiscNOf
import Definitions.hex_50.hex_96.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_EventuallySatV
import Definitions.hex_31.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocEqOneOfMemGam
import Definitions.hex_16.hex_09.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsIrreducibleIff
import Definitions.hex_09.hex_d6.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_FiniteDiscreteFamilies_LocalCompatibilityGL_GlobFix
import Theorems.hex_d7.hex_ac.Thm_GlobalTheory_GrowthComplete_IsCauchy_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Filter Topology
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC PositivityTheory.Rg.Rs GlobalTheory.CuspRep.LocEx
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.F5 PositivityTheory.Rg.BcB.F.F5.Bo
open PositivityTheory.Rg.BcB.F.F5.Bo.GlobalFixedVectorsAlt
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {N : ℕ}

theorem PositivityTheory.Rg.BcB.F.F5.Bo.GlobalFixedVectorsAlt.exists_finset_of_mem_nhds {H : Set (GL (Fin N) (Af E))} (hH : H ∈ 𝓝 1) :
    ∃ F : Finset (HeightOneSpectrum (𝓞 E)), ∀ g : GL (Fin N) (Af E),
      (∀ u, GeneralLinearGroup.map (pLoc E u) g ∈ GlobalTheory.LFun.KGL u N) →
      (∀ u ∈ F, GeneralLinearGroup.map (pLoc E u) g = 1) → g ∈ H := by sorry
