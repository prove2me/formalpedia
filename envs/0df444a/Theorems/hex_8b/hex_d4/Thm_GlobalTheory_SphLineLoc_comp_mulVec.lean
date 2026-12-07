-- Prove2me | Theorems.hex_8b.hex_d4.Thm_GlobalTheory_SphLineLoc_comp_mulVec
-- name    : GlobalTheory.SphLineLoc.comp_mulVec
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T22:38:49.424363+00:00
-- url     : https://prove2.me/theorems/8bd44ba6-44ca-501a-92d0-9b3d1da36ed2
-- title:
--   Sph Line Loc: comp mul Vec
-- statement:
--   The Sph Line Loc construction uses the comp mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalUnitaryIsoStabilizer.lean#L238-L255
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalUnitaryIsoStabilizer.lean#L238-L255

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8d.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAtAlt
import Definitions.hex_21.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocKLeLocU
import Definitions.hex_af.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InvMemDoubleCosetAndComm
import Definitions.hex_50.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueIsConjAt
import Definitions.hex_6d.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagrangianColumnsLinearParametrisationFinitePlac
import Definitions.hex_f7.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MajorantStabilizerIwasawaLine
import Definitions.hex_e2.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalUnitaryDeterminedBySplitImage
import Definitions.hex_7f.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalUnitaryIsoStabilizer
import Theorems.hex_15.hex_df.Thm_GlobalTheory_LFun_InertChart_comp_mulVec
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_74.hex_75.Thm_GlobalTheory_SplitHeckeLabel_comp_mulVec
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
noncomputable section
open GlobalTheory GlobalTheory.SphLineLoc
open GlobalTheory.InertLagParam GlobalTheory.UnitaryInjAtPlace
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
open GlobalTheory.KBridge
variable {n : ℕ}

theorem GlobalTheory.SphLineLoc.comp_mulVec {v : Pl F} {A : Matrix (Fin n) (Fin n) (AE F E)} (hA : At (evFin F v) (A - 1))
    (z : Fin n → AE F E) :
    (∀ i, infT F E ((A *ᵥ z) i) = infT F E (z i)) ∧
      (∀ u, u ≠ v → (fun i => compFin F E u ((A *ᵥ z) i)) = fun i => compFin F E u (z i)) ∧
      (fun i => compFin F E v ((A *ᵥ z) i)) = A.map (compFin F E v) *ᵥ fun i => compFin F E v (z i) := by sorry
