-- Prove2me | Theorems.hex_59.hex_25.Thm_GlobalTheory_LatCongImage_exists_nat_smul_mem_L0
-- name    : GlobalTheory.LatCongImage.exists_nat_smul_mem_L0
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T03:28:50.705557+00:00
-- url     : https://prove2.me/theorems/5925a2f6-fa7a-5392-bbdb-7bdcf3ecfd07
-- title:
--   Lat Cong Image: exists nat smul mem L0
-- statement:
--   The Lat Cong Image construction uses the exists nat smul mem L0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PrincipalCongruenceLevelContained.lean#L92-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PrincipalCongruenceLevelContained.lean#L92-L99

import Definitions.hex_86.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StableIffCarrierEq
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_CoeSelfDualLatticeInFrameCoordinatesEq
import Definitions.hex_19.hex_10.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLatticeAdelicMatrixIntegralTranslate
import Definitions.hex_6a.hex_26.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNatSmulMemLattice
import Definitions.hex_50.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PrincipalCongruenceLevelContained
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3
noncomputable section
open GlobalTheory GlobalTheory.LatCongImage
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.LatCongImage.exists_nat_smul_mem_L0 {D : D7} (V : HSp D) (v : V.V) : ∃ d : ℕ, 0 < d ∧ (d : 𝓞 D.host.E) • v ∈ V.L0 := by sorry
