-- Prove2me | Theorems.hex_91.hex_7b.Thm_GlobalTheory_HodgeLat_fa_inl
-- name    : GlobalTheory.HodgeLat.fa_inl
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T13:48:14.807266+00:00
-- url     : https://prove2.me/theorems/917bd774-b9ed-5a02-a35d-5faeb60f29db
-- title:
--   Hodge Lat: fa inl
-- statement:
--   The Hodge Lat construction uses the fa inl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TermSumLocalEqGlobal.lean#L539-L549
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TermSumLocalEqGlobal.lean#L539-L549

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
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9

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
open Formalism.DegreeFormula Formalism.BasicNotions.DV GlobalTheory.VdmRec GlobalTheory.Published GlobalTheory.PairTerm GlobalTheory.ShFam.Pad.LieGen GlobalTheory.MixedLocalChains GlobalTheory.BundleChernComparison Formalism.L2.Geo
variable {D : D7} (O : Setup D)

theorem GlobalTheory.HodgeLat.fa_inl (a : ℕ → Bool) (R : ℝ) (r : Rt D.what₂.Tau O.N) :
    fa O a R (.inl r) = rootSym O.S.Dw a (some R) (tauEmb D r.1) r.2 := by sorry
