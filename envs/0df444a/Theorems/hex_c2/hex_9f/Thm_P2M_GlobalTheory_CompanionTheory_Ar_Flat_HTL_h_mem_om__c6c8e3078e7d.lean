-- Prove2me | Theorems.hex_c2.hex_9f.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Flat_HTL_h_mem_om__c6c8e3078e7d
-- name    : P2M_GlobalTheory_CompanionTheory_Ar_Flat_HTL_h_mem_om__c6c8e3078e7d
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T00:57:50.231264+00:00
-- url     : https://prove2.me/theorems/c29f7f25-1b2e-5c6b-9359-9813c682e7b2
-- title:
--   P2 M Global Theory Companion Theory Ar Flat HTL h mem om  c6c8e3078e7d: P2 M Global Theory Companion Theory Ar Flat HTL h mem om  c6c8e3078e7d
-- statement:
--   The P2 M Global Theory Companion Theory Ar Flat HTL h mem om  c6c8e3078e7d construction uses the P2 M Global Theory Companion Theory Ar Flat HTL h mem om  c6c8e3078e7d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HodgeTateFreeCmTypeWeight.lean#L198-L201
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HodgeTateFreeCmTypeWeight.lean#L198-L201

import Mathlib
import Definitions.hex_eb.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IntegralClosureHeightEqOneOfLiesOver
import Definitions.hex_ad.hex_a8.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_IsPolLatticePlane
import Definitions.hex_17.hex_75.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_HodgeTateNormComparison
import Definitions.hex_47.hex_6f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GenericCentreSpecializes
import Definitions.hex_a6.hex_f8.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ThmFlatA
import Definitions.hex_f0.hex_20.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Geometry__GagaSections_c8ce35651d051f04
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_4d.hex_6e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_OverZpOfInFibre
import Definitions.hex_8e.hex_17.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeTateFreeIntegralModelsStatement
import Definitions.hex_e0.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeTateFreeFlagLatticeLowerStatement
import Definitions.hex_9a.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeTateFreeFlagLatticeUpperStatement
import Definitions.hex_d2.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PointHTOfFarguesHodgeTateStatement
import Definitions.hex_5a.hex_43.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ChartSequenceHoldsStatement
import Definitions.hex_f8.hex_75.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HodgeTateChartDifferentGeneratorsStatement
import Definitions.hex_9e.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIffChartLocalizationStatement
import Definitions.hex_f9.hex_26.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsExtendLin
import Definitions.hex_af.hex_ba.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeTateChartDualActionStatement
import Definitions.hex_1c.hex_75.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeChartDualActionCompatStatement
import Definitions.hex_16.hex_65.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeComponentIntegralOverRingStatement
import Definitions.hex_86.hex_50.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeComponentResidueIntegralityStatement
import Definitions.hex_9c.hex_18.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeComponentReductionAtPStatement
import Definitions.hex_9f.hex_40.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeTateFreeCmTypeWeight
import Theorems.hex_af.hex_1f.Thm_P2M_PositivityTheory_HtPt_Ga_h_mem_om__8f02510cf154
import Theorems.hex_5c.hex_a2.Thm_P2M_PositivityTheory_HtPt_Gc_h_mem_om__b8b5bdb9e5b7

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HT GlobalTheory.CompanionTheory.Ar.Flat ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles Module GlobalTheory.CompanionTheory.Ar.Flat
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.HTL

theorem P2M_GlobalTheory_CompanionTheory_Ar_Flat_HTL_h_mem_om__c6c8e3078e7d {A K : Type} [CommRing A] [Field K] [Algebra A K] {E : Type} [Field E] [NumberField E]
    {c : E ≃+* E} {p R N : ℕ} {Ω : Type} [AddCommGroup Ω] [Module K Ω] [Module A Ω] [IsScalarTower A K Ω]
    (D : HTChart A K c p R N Ω) (x : Fin N → 𝓞 E) : D.h x ∈ D.om' := by sorry

alias «GlobalTheory».«CompanionTheory».«Ar».«Flat».«HTL».«h_mem_om'» := P2M_GlobalTheory_CompanionTheory_Ar_Flat_HTL_h_mem_om__c6c8e3078e7d
