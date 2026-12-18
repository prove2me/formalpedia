-- Prove2me | Theorems.hex_6d.hex_b1.Thm_UpperTheory_TNZ_Grp_P_nonint_memJ_right
-- name    : UpperTheory.TNZ.Grp.P_nonint.memJ_right
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T10:15:09.575492+00:00
-- url     : https://prove2.me/theorems/6db1e86f-e8ed-50cd-94f4-5aaab1d30ef4
-- title:
--   P nonint: mem J right
-- statement:
--   The P nonint construction uses the mem J right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/PNonint.lean#L347-L377
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/PNonint.lean#L347-L377

import Definitions.hex_99.hex_66.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_NonzeroLeviEigenvectorExists
import Definitions.hex_67.hex_83.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_PNonint
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_5f.hex_33.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_det
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_57.hex_a1.Thm_GlobalTheory_ChooseForms_single
import Theorems.hex_98.hex_c6.Thm_GlobalTheory_GLp_ParInd_InQ_det
import Theorems.hex_7b.hex_6b.Thm_GlobalTheory_GalTheta_IsTr_single
import Theorems.hex_ef.hex_5b.Thm_GlobalTheory_KaUnique_IsComb_single
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_e7.hex_49.Thm_GlobalTheory_NewPrime_IsChar_single
import Theorems.hex_ea.hex_39.Thm_GlobalTheory_SS_Smoothening_Cov_single
import Theorems.hex_61.hex_b0.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_GS_hcc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel Matrix
open UpperTheory UpperTheory.TNZ UpperTheory.TNZ.Grp
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
open UpperTheory.TNZ.Grp.P_nonint

theorem UpperTheory.TNZ.Grp.P_nonint.memJ_right {n : ℕ} (G : Grp k n) (g : GL (Fin n) k) (p : Fin n) (c : ℕ) {z : 𝒪[k]}
    (hz : z ∈ IsLocalRing.maximalIdeal 𝒪[k] ^ (c - 1)) (s : Fin n → k)
    (hs : ∀ i, valuation k (s i) ≤ 1) (hslt : ∀ i, G.bl p < G.bl i → valuation k (s i) < 1)
    (hcc : ∀ i, G.bl p < G.bl i → s i ≠ 0 → cc G.μ (G.bl p) (G.bl i) ≤ c)
    (hg : (g : Matrix (Fin n) (Fin n) k) = 1 + vecMulVec (fun i => (z : k) * s i) (Pi.single p 1))
    (hdet : valuation k (g : Matrix (Fin n) (Fin n) k).det = 1) : g ∈ G.JSet := by sorry
