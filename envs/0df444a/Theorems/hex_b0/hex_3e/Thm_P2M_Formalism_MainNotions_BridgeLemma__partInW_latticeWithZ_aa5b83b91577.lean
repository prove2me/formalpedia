-- Prove2me | Theorems.hex_b0.hex_3e.Thm_P2M_Formalism_MainNotions_BridgeLemma__partInW_latticeWithZ_aa5b83b91577
-- name    : P2M_Formalism_MainNotions_BridgeLemma__partInW_latticeWithZ_aa5b83b91577
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:00:03.755304+00:00
-- url     : https://prove2.me/theorems/b03ec96c-c491-5e29-9d48-49049434a9a7
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  part In W lattice With Z aa5b83b91577: P2 M Formalism Main Notions Bridge Lemma  part In W lattice With Z aa5b83b91577
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  part In W lattice With Z aa5b83b91577 construction uses the P2 M Formalism Main Notions Bridge Lemma  part In W lattice With Z aa5b83b91577 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/GluingMassOfGluingFacts.lean#L70-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/GluingMassOfGluingFacts.lean#L70-L84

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

theorem P2M_Formalism_MainNotions_BridgeLemma__partInW_latticeWithZ_aa5b83b91577 (u : D.what₂.Word) {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T) (hz : F0.z = D.zmOf u) (Λ : LatV D) :
    intersectFirstSummand D (latticeWithZ D F0 Λ) = L0X D Λ (lf D F0) := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«partInW_latticeWithZ» := P2M_Formalism_MainNotions_BridgeLemma__partInW_latticeWithZ_aa5b83b91577
