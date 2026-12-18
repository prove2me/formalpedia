-- Prove2me | Theorems.hex_9d.hex_fc.Thm_GlobalTheory_ChainPts_SummandLat_isLocalRing_intO
-- name    : GlobalTheory.ChainPts.SummandLat.isLocalRing_intO
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-17T23:30:54.588518+00:00
-- url     : https://prove2.me/theorems/9dfc75d6-3e22-55b2-bc06-c10bc8a80a58
-- title:
--   Summand Lat: is Local Ring int O
-- statement:
--   The Summand Lat construction uses the is Local Ring int O property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFrameLocal.lean#L24-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFrameLocal.lean#L24-L41

import Mathlib
import Definitions.hex_63.hex_94.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GrNormCompCast
import Definitions.hex_0f.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectionOfFrameIsFrameStatement
import Definitions.hex_d9.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReprMapOfBasis
import Definitions.hex_f1.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRelRight
import Definitions.hex_32.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCombAtGSubIff
import Definitions.hex_8f.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentOfChartFrameStatement
import Definitions.hex_d1.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrameLocal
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
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory GlobalTheory.QCoh GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ChainPts
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory GlobalTheory.ChainPts GlobalTheory.ChainPts.SummandLat

theorem GlobalTheory.ChainPts.SummandLat.isLocalRing_intO (C : Type) [NormedField C] [IsUltrametricDist C] : IsLocalRing ↥(intO C) := by sorry
