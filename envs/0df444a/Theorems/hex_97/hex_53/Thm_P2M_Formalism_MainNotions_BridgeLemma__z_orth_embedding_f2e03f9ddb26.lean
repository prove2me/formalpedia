-- Prove2me | Theorems.hex_97.hex_53.Thm_P2M_Formalism_MainNotions_BridgeLemma__z_orth_embedding_f2e03f9ddb26
-- name    : P2M_Formalism_MainNotions_BridgeLemma__z_orth_embedding_f2e03f9ddb26
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T11:56:38.645318+00:00
-- url     : https://prove2.me/theorems/97537935-a369-5ef4-9d9f-f360d06e3812
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  z orth embedding f2e03f9ddb26: P2 M Formalism Main Notions Bridge Lemma  z orth embedding f2e03f9ddb26
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  z orth embedding f2e03f9ddb26 construction uses the P2 M Formalism Main Notions Bridge Lemma  z orth embedding f2e03f9ddb26 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/GluingMassOfGluingFacts.lean#L64-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/GluingMassOfGluingFacts.lean#L64-L68

import Definitions.hex_84.hex_e2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_CardOrbitMulCardStabilizer
import Definitions.hex_7b.hex_a6.Def_Formalism_ThetaLiftIndependence_ThetaOrbitSums_LatLiftIndep
import Definitions.hex_ef.hex_cf.Def_Formalism_HermitianLattices_FinalNeighbourConstruct
import Definitions.hex_16.hex_5e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_GluingMassOfGluingFacts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open NumberField Module Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.HermitianLatticesTheory Formalism.ThetaLiftIndependence.LatticeLiftIndependence
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)

theorem P2M_Formalism_MainNotions_BridgeLemma__z_orth_embedding_f2e03f9ddb26 (u : D.what₂.Word) (w : (D.sp.X 0).V) : (VS D).hT (D.zmOf u) (D.sp.iXY 0 w) = 0 := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«z_orth_embedding» := P2M_Formalism_MainNotions_BridgeLemma__z_orth_embedding_f2e03f9ddb26
