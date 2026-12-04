-- Prove2me | Theorems.hex_86.hex_71.Thm_GlobalTheory_CompanionTheory_Ar_EigBase_mem_pull_iff
-- name    : GlobalTheory.CompanionTheory.Ar.EigBase.mem_pull_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T06:24:24.498727+00:00
-- url     : https://prove2.me/theorems/86714e04-1c64-5200-a85f-7d720bcac894
-- title:
--   Eig Base: mem pull iff
-- statement:
--   The Eig Base construction uses the mem pull iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsCoordsForComponent.lean#L80-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsCoordsForComponent.lean#L80-L95

import Mathlib
import Definitions.hex_bf.hex_f0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EmbedsGeneric
import Definitions.hex_b2.hex_f7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_GoodOrigin
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_97.hex_d7.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FlatLineGenerator
import Definitions.hex_99.hex_a0.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CardComapMulFinsumEqFinsumFibres
import Definitions.hex_1f.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_LawsProved
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_ce.hex_b7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PullCub
import Definitions.hex_38.hex_53.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenericCoordsDescendSubfield
import Definitions.hex_4f.hex_23.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsCoordsOfGenericPointStatement
import Definitions.hex_64.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlagModelCommonRefinementStatement
import Definitions.hex_71.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SncModelReindexedCoordsStatement
import Definitions.hex_3e.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComplexCoordsReindexedStatement
import Definitions.hex_f6.hex_94.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComponentGenericIsGenericPointStatement
import Definitions.hex_a1.hex_11.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenericPointFactorsOpenStatement
import Definitions.hex_6e.hex_58.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenLatticeConstantRankStatement
import Definitions.hex_57.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoherentLatticeClosureStatement
import Definitions.hex_9e.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIffChartLocalizationStatement
import Definitions.hex_f7.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDomainAndIsIntegrallyClosedAtPrimeOfSmoothOfCo
import Definitions.hex_f8.hex_18.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelExistsUniqueAct
import Definitions.hex_f5.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsCoordsForComponent
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.EigBase
variable {X X' : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X} {Li : Type} [AddCommGroup Li]
  [Module Ω Li]

theorem GlobalTheory.CompanionTheory.Ar.EigBase.mem_pull_iff {ξ' : Spec (CommRingCat.of Ω) ⟶ X'} {g : X' ⟶ X} (L : Lat ξ Li) (q : Cpt ξ')
    (h : genPt ξ ⤳ g q.1) (hr : regAt ξ' q = regAt ξ ⟨g q.1, h⟩) (e : Li) :
    e ∈ L.pull ξ' g (AddMonoidHom.id Li) q ↔ e ∈ L ⟨g q.1, h⟩ := by sorry
