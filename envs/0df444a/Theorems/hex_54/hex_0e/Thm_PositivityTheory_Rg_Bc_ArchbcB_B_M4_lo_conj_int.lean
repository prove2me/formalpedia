-- Prove2me | Theorems.hex_54.hex_0e.Thm_PositivityTheory_Rg_Bc_ArchbcB_B_M4_lo_conj_int
-- name    : PositivityTheory.Rg.Bc.ArchbcB.B.M4.lo_conj_int
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T18:45:11.63904+00:00
-- url     : https://prove2.me/theorems/540e28fc-00b7-5b9f-a28e-044943d529e2
-- title:
--   M4: lo conj int
-- statement:
--   The M4 construction uses the lo conj int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/IwahoriFactorisation/TwistedConjugationNorms/HilbertNinetyNorms/IwFacts.lean#L109-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/IwahoriFactorisation/TwistedConjugationNorms/HilbertNinetyNorms/IwFacts.lean#L109-L129

import Mathlib
import Definitions.hex_f9.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SimpleTwistedTraceFormulaStable
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_af.hex_fe.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_LocalBaseChange_ElementaryCosets_CosetMap
import Definitions.hex_cf.hex_de.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_TwistedConjugationNorms_OneCoset
import Definitions.hex_70.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsValueSubset
import Definitions.hex_af.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwahoriGlCasselmanDatum
import Definitions.hex_1d.hex_21.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IwahoriProjSurjective
import Definitions.hex_2c.hex_95.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_TwistedConjugationNorms_HilbertNinetyNorms_IwFacts
import Theorems.hex_b6.hex_e1.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_M4
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_9d.hex_76.Thm_GlobalTheory_CompanionTheory_LbElem_ConjMonomial_mem_tor_of_offDiag
import Theorems.hex_9a.hex_b8.Thm_GlobalTheory_CompanionTheory_LbElem_ConjMonomial_tor_offDiag
import Theorems.hex_fa.hex_42.Thm_GlobalTheory_CompanionTheory_LbElem_IwahoriLDU_mem_Nlo_of
import Theorems.hex_9f.hex_95.Thm_GlobalTheory_CompanionTheory_LbElem_IwahoriLDU_mem_Nup_of
import Theorems.hex_eb.hex_02.Thm_GlobalTheory_CompanionTheory_LbElem_JPredDom_exists_contract
import Theorems.hex_ff.hex_6f.Thm_GlobalTheory_CompanionTheory_LbElem_JPredDom_exists_value_subset
import Theorems.hex_c7.hex_1c.Thm_GlobalTheory_CompanionTheory_LbElem_JPredDom_levi_comm
import Theorems.hex_81.hex_97.Thm_GlobalTheory_CompanionTheory_LbElem_JPredDom_lo_entries
import Theorems.hex_d9.hex_b7.Thm_GlobalTheory_CompanionTheory_LbElem_JPredDom_ratio_lt_one
import Theorems.hex_ca.hex_24.Thm_GlobalTheory_CompanionTheory_LbElem_JPredDom_sub_one_le
import Theorems.hex_19.hex_4b.Thm_GlobalTheory_CompanionTheory_LbElem_JPredDom_torEmb_diag
import Theorems.hex_cd.hex_d4.Thm_GlobalTheory_CompanionTheory_LbElem_JPredDom_up_entries
import Theorems.hex_e2.hex_86.Thm_GlobalTheory_CompanionTheory_LbElem_JPredDom_val_inv_diag
import Theorems.hex_82.hex_be.Thm_GlobalTheory_CompanionTheory_LbElem_MonomialInJ_diag_ne_zero_of_offDiag
import Theorems.hex_3d.hex_00.Thm_GlobalTheory_CompanionTheory_LbElem_MonomialInJ_nlo_entries
import Theorems.hex_d1.hex_d3.Thm_GlobalTheory_CompanionTheory_LbElem_MonomialInJ_nup_entries
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL ValuativeRel PositivityTheory.Lbc Matrix
open GlobalTheory.CompanionTheory.LbElem.JPredDom (torEmb_diag up_entries lo_entries ratio_lt_one exists_contract exists_value_subset
  sub_one_le levi_comm val_inv_diag)
open GlobalTheory.CompanionTheory.LbElem.MonomialInJ (nup_entries nlo_entries diag_ne_zero_of_offDiag)
open GlobalTheory.CompanionTheory.LbElem.ConjMonomial (tor_offDiag mem_tor_of_offDiag)
open GlobalTheory.CompanionTheory.LbElem.IwahoriLDU (mem_Nup_of mem_Nlo_of)
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Bc PositivityTheory.Rg.Bc.ArchbcB PositivityTheory.Rg.Bc.ArchbcB.B PositivityTheory.Rg.Bc.ArchbcB.B.M4
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem PositivityTheory.Rg.Bc.ArchbcB.B.M4.lo_conj_int {n : ℕ} {t m : GL (Fin n) k} {d : Fin n → k}
    (ht : (t : Matrix (Fin n) (Fin n) k) = Matrix.diagonal d)
    (hinc : ∀ i j : Fin n, i < j → valuation k (d i) < valuation k (d j))
    (hm : m ∈ iwahori k (Fin n)) (hN : m ∈ Nlo k n) (i j : Fin n) :
    valuation k (((t⁻¹ * m * t : GL (Fin n) k) : Matrix (Fin n) (Fin n) k) i j) ≤
      valuation k ((m : Matrix (Fin n) (Fin n) k) i j) := by sorry
