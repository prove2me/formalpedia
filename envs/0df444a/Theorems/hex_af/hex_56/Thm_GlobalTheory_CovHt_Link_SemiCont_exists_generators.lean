-- Prove2me | Theorems.hex_af.hex_56.Thm_GlobalTheory_CovHt_Link_SemiCont_exists_generators
-- name    : GlobalTheory.CovHt.Link.SemiCont.exists_generators
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-17T21:54:30.842845+00:00
-- url     : https://prove2.me/theorems/af5617fb-dafe-5fc1-abf5-16d4ac2c5a26
-- title:
--   Semi Cont: exists generators
-- statement:
--   The Semi Cont construction uses the exists generators property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PadicPointAffineApprox.lean#L69-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PadicPointAffineApprox.lean#L69-L81

import Mathlib
import Definitions.hex_51.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DrAtNonneg
import Definitions.hex_45.hex_40.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GrNormPosOfBasis
import Definitions.hex_59.hex_01.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DualGramInterpGram
import Definitions.hex_23.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAffineEigenframeFlag
import Definitions.hex_20.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TangentBasisOfSplitTorsion
import Definitions.hex_da.hex_55.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAffineStableTangentBasis
import Definitions.hex_9d.hex_78.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PreModelChartValues
import Definitions.hex_3f.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicPointAffineApprox
import Theorems.hex_98.hex_4f.Thm_GlobalTheory_CMSpreadCompare_exists_generators
import Theorems.hex_ce.hex_d4.Thm_GlobalTheory_ZH_MinorModel_exists_generators

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Pad.Guard GlobalTheory.TrueGeo GlobalTheory.Cartier
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory.FlagEmb (StabBasis Tn)
open GlobalTheory GlobalTheory.CovHt GlobalTheory.CovHt.Link GlobalTheory.CovHt.Link.SemiCont

theorem GlobalTheory.CovHt.Link.SemiCont.exists_generators (R : Type) [CommRing R] (h : (Int.castRingHom R).FiniteType) :
    ∃ G : Finset R, ∀ (C : Type) [NormedField C] [IsUltrametricDist C] (χ : R →+* C),
      (∀ g ∈ G, χ g ∈ intO C) → ∀ a, χ a ∈ intO C := by sorry
