-- Prove2me | Theorems.hex_69.hex_3d.Thm_GlobalTheory_CompanionTheory_IwHeckeMul_fibre_coset
-- name    : GlobalTheory.CompanionTheory.IwHeckeMul.fibre_coset
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T20:19:51.785121+00:00
-- url     : https://prove2.me/theorems/693d5caf-4161-5bb7-96e3-c2faa262cab7
-- title:
--   Iw Hecke Mul: fibre coset
-- statement:
--   The Iw Hecke Mul construction uses the fibre coset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IwahoriHeckeSumAdditive.lean#L22-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IwahoriHeckeSumAdditive.lean#L22-L37

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_93.hex_17.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DoubleCosetMultiplication
import Definitions.hex_bb.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCompactSupportDcos
import Definitions.hex_6d.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeAlgebraStructure
import Definitions.hex_35.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwahoriHeckeSumAdditive
import Theorems.hex_b3.hex_d1.Thm_Formalism_DoubleCosetMeasures_P_GeneralLinearIntegersOpenCompact_conj_entry
import Theorems.hex_2b.hex_65.Thm_Formalism_FourierDecayAlt_P_CapelliWordSumExpansion_conj_entry
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_99.hex_cc.Thm_GlobalTheory_BorelUMod_conj_entry
import Theorems.hex_16.hex_9a.Thm_GlobalTheory_CompanionTheory_DcosProduct_conj_entry
import Theorems.hex_24.hex_c4.Thm_GlobalTheory_CompanionTheory_DcosProduct_inv_mul_mem_of_dc
import Theorems.hex_50.hex_bf.Thm_GlobalTheory_CompanionTheory_DcosProduct_mem_dc_mul
import Theorems.hex_6f.hex_27.Thm_GlobalTheory_CompanionTheory_DcosProduct_tdiag_add
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Polynomial Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open GlobalTheory.CompanionTheory.DcosProduct (dc mem_dc_mul inv_mul_mem_of_dc tdiag_add conj_entry)
open PositivityTheory.Rg.BcN.F2 (hconv hk IsHk)
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IwHeckeMul
variable {G : Type} [Group G]

theorem GlobalTheory.CompanionTheory.IwHeckeMul.fibre_coset {I : Subgroup G} {t t' : G}
    (hf : ∀ g ∈ I, ∃ a ∈ I, ∃ b ∈ I, g = a * b ∧ t * a * t⁻¹ ∈ I ∧ t'⁻¹ * b * t' ∈ I)
    (hc : ∀ g ∈ I, (t * t')⁻¹ * g * (t * t') ∈ I → t⁻¹ * g * t ∈ I)
    {i i' z : G} (hi : i ∈ I) (hi' : i' ∈ I) (h1 : z ∈ dc I t)
    (h2 : z⁻¹ * (i * (t * t') * i') ∈ dc I t') : (i * t)⁻¹ * z ∈ I := by sorry
