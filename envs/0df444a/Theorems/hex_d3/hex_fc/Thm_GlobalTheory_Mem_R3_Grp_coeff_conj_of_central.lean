-- Prove2me | Theorems.hex_d3.hex_fc.Thm_GlobalTheory_Mem_R3_Grp_coeff_conj_of_central
-- name    : GlobalTheory.Mem.R3.Grp.coeff_conj_of_central
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:47:47.897546+00:00
-- url     : https://prove2.me/theorems/d3fc37cd-ae49-519e-a72f-899d56702e30
-- title:
--   Grp: coeff conj of central
-- statement:
--   The Grp construction uses the coeff conj of central property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsFiniteGroupGoodSetLevelsCharacters.lean#L17-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsFiniteGroupGoodSetLevelsCharacters.lean#L17-L21

import Mathlib
import Definitions.hex_34.hex_80.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FieldValuesMemFixedField
import Definitions.hex_79.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteGroupIdentificationFixedPlacesStatement
import Definitions.hex_57.hex_43.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsGoodCharacterSetIdempotentCoeffCoefficientStatement
import Definitions.hex_22.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UpperUnipotentGenericCharacterMemIntegralFieldStatement
import Definitions.hex_4a.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ColumnFaceLevelsBaseLevelSymmetricLevelStatement
import Definitions.hex_a2.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PsiLevelPairCompatibleOfColumnLevelsStatement
import Definitions.hex_e3.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteGroupGoodSetLevelsCharacters
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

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
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.Col2
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Grp

theorem GlobalTheory.Mem.R3.Grp.coeff_conj_of_central {G : Type} [Group G] (e : MonoidAlgebra ℂ G) (he : ∀ x, x * e = e * x) (k g : G) :
    e.coeff (k * g * k⁻¹) = e.coeff g := by sorry
