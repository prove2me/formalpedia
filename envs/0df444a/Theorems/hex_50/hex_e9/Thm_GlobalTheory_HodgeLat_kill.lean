-- Prove2me | Theorems.hex_50.hex_e9.Thm_GlobalTheory_HodgeLat_kill
-- name    : GlobalTheory.HodgeLat.kill
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T13:57:25.434899+00:00
-- url     : https://prove2.me/theorems/50e935a7-96ae-50ef-9b29-a56fb32d8925
-- title:
--   Hodge Lat: kill
-- statement:
--   The Hodge Lat construction uses the kill property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TermSumLocalEqGlobal.lean#L299-L331
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TermSumLocalEqGlobal.lean#L299-L331

import Mathlib
import Definitions.hex_0f.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHtFunGenericIff
import Definitions.hex_1d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HypothesesX
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_44.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsX
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_dd.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMonomialEqProd
import Definitions.hex_65.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ArTopTrue
import Definitions.hex_8d.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagAtWholeSymbolReindexedStatement
import Definitions.hex_ac.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairStatementOfHeightAlterationStatement
import Definitions.hex_17.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChainStatementOfPublishedInputsStatement
import Definitions.hex_93.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalOfHasChainAtPrime
import Definitions.hex_6c.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RootLetterInjective
import Definitions.hex_bc.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdmissibleModelCommutes
import Definitions.hex_ba.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenAwayAgree
import Definitions.hex_1e.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LetterHeightDifferenceBounded
import Definitions.hex_1e.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialNumeratorLinearExtension
import Definitions.hex_87.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TermSumLocalEqGlobal
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_75.hex_05.Thm_Formalism_DivisionValues_LocalCovolumeBasis_kill
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_AmpleLocal_kill
import Theorems.hex_df.hex_48.Thm_GlobalTheory_CatCoh_Desc_IsSec_kill
import Theorems.hex_ac.hex_27.Thm_GlobalTheory_Chow_IsBlockHomogeneous_rename
import Theorems.hex_fa.hex_4e.Thm_GlobalTheory_FlagPairExists_single
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some
import Theorems.hex_0e.hex_ad.Thm_GlobalTheory_IsSmoothBlowupSeq_single
import Theorems.hex_ef.hex_5b.Thm_GlobalTheory_KaUnique_IsComb_single
import Theorems.hex_94.hex_29.Thm_GlobalTheory_RingChain_FrobLin_ind
import Theorems.hex_ea.hex_39.Thm_GlobalTheory_SS_Smoothening_Cov_single
import Theorems.hex_0c.hex_9b.Thm_GlobalTheory_TorsionCompare_UniversalJets_rename
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ArInt GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.VertForm GlobalTheory.TrivFlag GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.TrueCx
open scoped Classical
open MvPolynomial
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HodgeLat
open Formalism.DegreeFormula Formalism.BasicNotions.DV GlobalTheory.VdmRec GlobalTheory.Published
variable {D : D7} {O : Setup D}

theorem GlobalTheory.HodgeLat.kill (h2 : Hypotheses2) (hH : HypothesesH) (hRA : RegularAlteration) (hSW : ScholzeWeinsteinB) (hO : O.Core)
    (R : ℝ) (hR : 2 ≤ R) (c : O.s.Comp) {ι : Type} [Fintype ι] (w : ι → Sym D.host.E →₀ ℤ) (hw : ∀ i, Good R (w i))
    (T S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ p ∈ T) (s : Fin (D.R.f * O.N) ⊕ Fin (D.R.f * O.N) → ι)
    (hs : ∀ l, w (s l) = wholeSym (ArIn.ind T) (some R) l) (i₀ i₁ : ι) {a a' : Sym D.host.E} {n : ℤ} (hn : n ≠ 0)
    (h₀ : w i₀ = Finsupp.single a n) (h₁ : w i₁ = Finsupp.single a' n) {z : Letter O.S.Dw}
    (h : letterOf O.S.Dw a.2.2 = some z) (h' : letterOf O.S.Dw a'.2.2 = some z)
    (hq : ∀ q ∉ S, q.Prime → (a.1 q = a'.1 q ∧ (a.2.2 = a'.2.2 ∨ ¬ q ∣ (NumberField.discr D.host.E).natAbs)))
    (G : MvPolynomial ι ℝ) :
    cNum O c (rename w ((∑ l, X (s l) ^ 2) * ((X i₀ - X i₁) * G))) = 0 := by sorry
