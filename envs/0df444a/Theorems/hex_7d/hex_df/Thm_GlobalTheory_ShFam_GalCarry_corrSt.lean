-- Prove2me | Theorems.hex_7d.hex_df.Thm_GlobalTheory_ShFam_GalCarry_corrSt
-- name    : GlobalTheory.ShFam.GalCarry.corrSt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T01:47:35.374082+00:00
-- url     : https://prove2.me/theorems/7ddf5232-aca1-5f1e-a73c-7be6928ebf07
-- title:
--   Gal Carry: corr St
-- statement:
--   The Gal Carry construction uses the corr St property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CorrespondenceStatement.lean#L34-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CorrespondenceStatement.lean#L34-L77

import Mathlib
import Definitions.hex_92.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecializationMapCompUniversalSection
import Definitions.hex_53.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_Side
import Definitions.hex_84.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsIsoOfBijectiveGeomPointsSmoothProjCharZero
import Definitions.hex_ea.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SideGenericPointLiftStatement
import Definitions.hex_0f.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SideGenericPointRelationStatement
import Definitions.hex_ce.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuativeLiftUniqueClosedPointStatement
import Definitions.hex_9a.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtendGenericPointMorphismOfStalksStatement
import Definitions.hex_64.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericPointRelationOfMorphismStatement
import Definitions.hex_29.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CorrespondenceStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.GalCarry
set_option autoImplicit false
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.GalCarry
open GlobalTheory.ShFam.GalCarry.Corr

theorem GlobalTheory.ShFam.GalCarry.corrSt : CorrSt := by sorry
