-- Prove2me | Theorems.hex_8f.hex_5a.Thm_GlobalTheory_CompanionTheory_Ar_Br_CvRule_exOf_add_detE
-- name    : GlobalTheory.CompanionTheory.Ar.Br.CvRule.exOf_add_detE
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:48:37.370517+00:00
-- url     : https://prove2.me/theorems/8f5adf37-f06d-5268-99d5-ee9d8bdd3298
-- title:
--   Cv Rule: ex Of add det E
-- statement:
--   The Cv Rule construction uses the ex Of add det E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/FlatOnModelExistsRulSections.lean#L53-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/FlatOnModelExistsRulSections.lean#L53-L99

import Mathlib
import Definitions.hex_b8.hex_e2.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_HasBareNormDisc
import Definitions.hex_f0.hex_20.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Geometry__GagaSections_c8ce35651d051f04
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_80.hex_9f.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FlatDegree
import Definitions.hex_32.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompHt
import Definitions.hex_fd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HtValOnSubset
import Definitions.hex_88.hex_02.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlatLineIdempotentSectionsStatement
import Definitions.hex_b8.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlatLineIdempotentSections
import Definitions.hex_d4.hex_65.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FramePointVectors
import Definitions.hex_e7.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FrameBorelChangeVectors
import Definitions.hex_8b.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FlatOnModelExistsRulSections
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Br
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Br GlobalTheory.CompanionTheory.Ar.Br.CvRule
open GlobalTheory.CompanionTheory.Ar.Flat.RuleGlue
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l}

theorem GlobalTheory.CompanionTheory.Ar.Br.CvRule.exOf_add_detE (τ : GlobalTheory.AllWt.Psi H) (i : Formalism.L2.Pj.Ix D) :
    GlobalTheory.AllWt.exOf D (GlobalTheory.FlatLine.flatWt D τ) 0 i + (detE D τ.1 i : ℤ) =
      (detE D (ComplexEmbedding.conjugate τ.1) i : ℤ) := by sorry
