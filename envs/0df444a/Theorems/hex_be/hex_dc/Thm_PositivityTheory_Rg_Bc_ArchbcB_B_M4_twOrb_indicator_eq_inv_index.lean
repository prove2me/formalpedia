-- Prove2me | Theorems.hex_be.hex_dc.Thm_PositivityTheory_Rg_Bc_ArchbcB_B_M4_twOrb_indicator_eq_inv_index
-- name    : PositivityTheory.Rg.Bc.ArchbcB.B.M4.twOrb_indicator_eq_inv_index
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T19:14:06.116172+00:00
-- url     : https://prove2.me/theorems/bedc8327-cdf4-5c2b-9b33-8edb3067ab22
-- title:
--   M4: tw Orb indicator eq inv index
-- statement:
--   The M4 construction uses the tw Orb indicator eq inv index property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/IwahoriFactorisation/TwistedConjugationNorms/RelIndexNeZeroOfCompactOpen.lean#L60-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/IwahoriFactorisation/TwistedConjugationNorms/RelIndexNeZeroOfCompactOpen.lean#L60-L141

import Mathlib
import Definitions.hex_f9.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SimpleTwistedTraceFormulaStable
import Definitions.hex_94.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitalIntegralEqSumSmallerLevelStatement
import Definitions.hex_23.hex_fd.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_TwistedConjugationNorms_RelIndexNeZeroOfCompactOpen
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_c3.hex_3f.Thm_P2M_GlobalTheory_IdemSupport_Comparison__conj_4f83c64c4ad3
import Theorems.hex_18.hex_76.Thm_P2M_GlobalTheory_UnitaryHeckeBaseChange_Comparison__conj_19ccfbdd0c08

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.BCT
open scoped Classical
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Bc PositivityTheory.Rg.Bc.ArchbcB PositivityTheory.Rg.Bc.ArchbcB.B PositivityTheory.Rg.Bc.ArchbcB.B.M4
variable {G : Type} [Group G]

theorem PositivityTheory.Rg.Bc.ArchbcB.B.M4.twOrb_indicator_eq_inv_index [TopologicalSpace G] [IsTopologicalGroup G] (θ : G →* G)
    (K I : Subgroup G) (hKo : IsOpen (K : Set G)) (hKc : IsCompact (K : Set G)) (hθK : ∀ k ∈ K, θ k ∈ K)
    (hI : IsLevel θ K I) (δ : G) (X : Set G) (hXI : ∀ i ∈ I, ∀ x, (i * x ∈ X ↔ x ∈ X) ∧ (x * i ∈ X ↔ x ∈ X))
    (hXc : HasCompactSupport (X.indicator (1 : G → ℂ))) (p0 : G)
    (hP : ∀ p : G, p⁻¹ * δ * θ p ∈ X ↔ ∃ c ∈ twCent θ δ, ∃ i ∈ I, p = c * p0 * i)
    (hcpt : cptPart (twCent θ δ) ≤ I.map (MulAut.conj p0).toMonoidHom) :
    twOrb θ K δ (X.indicator 1) = ((I.relIndex K : ℕ) : ℂ)⁻¹ := by sorry
