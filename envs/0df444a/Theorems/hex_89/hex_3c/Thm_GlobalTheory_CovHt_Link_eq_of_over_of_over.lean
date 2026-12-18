-- Prove2me | Theorems.hex_89.hex_3c.Thm_GlobalTheory_CovHt_Link_eq_of_over_of_over
-- name    : GlobalTheory.CovHt.Link.eq_of_over_of_over
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-17T21:57:30.316558+00:00
-- url     : https://prove2.me/theorems/893c337e-9f9a-563f-be24-582946304d57
-- title:
--   Link: eq of over of over
-- statement:
--   The Link construction uses the eq of over of over property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HomNormSqEqInfiniteSq.lean#L103-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HomNormSqEqInfiniteSq.lean#L103-L107

import Mathlib
import Definitions.hex_76.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeVolSlopeOfTendsto
import Definitions.hex_07.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAutomorphismOrthogonalPointStatement
import Definitions.hex_fe.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagComponentFramePointRelationStatement
import Definitions.hex_41.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPnHodgeLwEq
import Definitions.hex_b1.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantNormFlatSectionEqNormDivNormDet
import Definitions.hex_68.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PreimageConnectedComponentMem
import Definitions.hex_c5.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagComponentsBijectModuliComponentsStatement
import Definitions.hex_8f.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomNormSqEqInfiniteSq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovHt.Link GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.ProjVar GlobalTheory.Cartier GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal
open CategoryTheory AlgebraicGeometry GlobalTheory.ShFam.DeKeyTrue GlobalTheory.TrueGeo GlobalTheory.ProjVar.Var GlobalTheory.CxPts GlobalTheory.Toroidal Formalism.L2.Geo
open GlobalTheory GlobalTheory.CovHt GlobalTheory.CovHt.Link

theorem GlobalTheory.CovHt.Link.eq_of_over_of_over {D : D7} {A : Amb D} {N j : ℕ} {S : Sig A N j} {κ : Lv A} {s : FinalTheorems S κ} (Φ : s.Flag) (k : s.Comp)
    {Z Z' : Comp s.Xo κ.c} (h : Over Φ k Z) (h' : Over Φ k Z') : Z = Z' := by sorry
