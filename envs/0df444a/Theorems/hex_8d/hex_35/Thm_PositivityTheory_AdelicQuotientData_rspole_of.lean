-- Prove2me | Theorems.hex_8d.hex_35.Thm_PositivityTheory_AdelicQuotientData_rspole_of
-- name    : PositivityTheory.AdelicQuotientData.rspole_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-07T21:48:10.55014+00:00
-- url     : https://prove2.me/theorems/8d35375e-095f-5c1c-a9e3-d5c7c27b0308
-- title:
--   Adelic Quotient Data: rspole of
-- statement:
--   The Adelic Quotient Data construction uses the rspole of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/PRSPole.lean#L35-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/PRSPole.lean#L35-L93

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_6b.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspDiscreteDecompositionGL_cc6f76c3b871ab14
import Definitions.hex_bf.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspRapidDecaySiegelGL
import Definitions.hex_6f.hex_7c.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_PRSPole
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open GlobalTheory.CuspGeneric GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.DiscSpec PositivityTheory.jumpWindows PositivityTheory.RgJS
open GroundTheory.Automorphic GroundTheory.Automorphic.FourierWhittaker GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.Spherical
open scoped ENNReal ComplexConjugate
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.AdelicQuotientData
open Classical

theorem PositivityTheory.AdelicQuotientData.rspole_of : GlobalTheory.Published.JacquetShalikaBound → jumpWindows.G1 → jumpWindows.StandardCharacterExists → W0 → E2 → M1 → KIR → KSec → CornerEmbedding → KLt1 → KLt2 → LastRowCutoff → KEq1 → KEq2 → ORT → KY → RSPole := by sorry
