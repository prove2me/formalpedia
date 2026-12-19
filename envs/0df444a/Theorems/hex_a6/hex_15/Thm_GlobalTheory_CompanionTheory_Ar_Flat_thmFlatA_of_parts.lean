-- Prove2me | Theorems.hex_a6.hex_15.Thm_GlobalTheory_CompanionTheory_Ar_Flat_thmFlatA_of_parts
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.thmFlatA_of_parts
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T11:24:54.780161+00:00
-- url     : https://prove2.me/theorems/a6157ed3-bc93-5392-b6fb-ecd89f906b8a
-- title:
--   Flat: thm Flat A of parts
-- statement:
--   The Flat construction uses the thm Flat A of parts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FlatTheoremOfParts.lean#L106-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FlatTheoremOfParts.lean#L106-L145

import Mathlib
import Definitions.hex_a6.hex_f8.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ThmFlatA
import Definitions.hex_97.hex_d7.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FlatLineGenerator
import Definitions.hex_99.hex_a0.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CardComapMulFinsumEqFinsumFibres
import Definitions.hex_c1.hex_77.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FinConstFor
import Definitions.hex_13.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FiniteNormZeroOutsideDenomStatement
import Definitions.hex_d7.hex_93.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsClopenIrreducibleCptStatement
import Definitions.hex_fc.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlatGenFrameComplexCompatStatement
import Definitions.hex_e1.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenericFibreUniformisedFrameStatement
import Definitions.hex_63.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PadicEmbeddingValuationSubringStatement
import Definitions.hex_2c.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FiniteConstantAllHoldsStatement
import Definitions.hex_a6.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_LogIdealSupportFiniteStatement
import Definitions.hex_d3.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_PadicEmbeddingDiscreteValuationRingStatement
import Definitions.hex_3e.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlatTheoremOfParts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
open GlobalTheory.CompanionTheory.Ar.Flat.TopA

theorem GlobalTheory.CompanionTheory.Ar.Flat.thmFlatA_of_parts : PartI → FlatLineGenerator → FlatLineGeneratorComponent → FinConst → ThmFlatA := by sorry
