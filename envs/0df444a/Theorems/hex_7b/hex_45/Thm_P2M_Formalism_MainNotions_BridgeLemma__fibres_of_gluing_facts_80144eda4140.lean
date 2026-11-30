-- Prove2me | Theorems.hex_7b.hex_45.Thm_P2M_Formalism_MainNotions_BridgeLemma__fibres_of_gluing_facts_80144eda4140
-- name    : P2M_Formalism_MainNotions_BridgeLemma__fibres_of_gluing_facts_80144eda4140
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:59:50.468568+00:00
-- url     : https://prove2.me/theorems/7b4528d2-4698-54a4-8e4c-f84d8edb706a
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  fibres of gluing facts 80144eda4140: P2 M Formalism Main Notions Bridge Lemma  fibres of gluing facts 80144eda4140
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  fibres of gluing facts 80144eda4140 construction uses the P2 M Formalism Main Notions Bridge Lemma  fibres of gluing facts 80144eda4140 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/GluingMassOfGluingFacts.lean#L125-L199
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/GluingMassOfGluingFacts.lean#L125-L199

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
open Classical

theorem P2M_Formalism_MainNotions_BridgeLemma__fibres_of_gluing_facts_80144eda4140 (D : D7) (u : D.what₂.Word) (hpos : IsPosDef (D.sp.X 0).hT)
    (h1 : LatticeClassesIff D u) (h2 : CardAutEqCardIsometryStabilizer D u) (h3 : IsometriesTransportLattices D u) (h4 : GluingCount D u)
    (h5 : OrthLatticesOneGenus D u) : FibresOrthLatticeOneGenus D u := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«fibres_of_gluing_facts» := P2M_Formalism_MainNotions_BridgeLemma__fibres_of_gluing_facts_80144eda4140
