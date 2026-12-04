-- Prove2me | Theorems.hex_d3.hex_ae.Thm_GlobalTheory_TrivOrderTieCompare_isClopen_comp
-- name    : GlobalTheory.TrivOrderTieCompare.isClopen_comp
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T18:44:15.52266+00:00
-- url     : https://prove2.me/theorems/d3aedd47-0a9a-5cce-9243-773a2007372a
-- title:
--   Triv Order Tie Compare: is Clopen comp
-- statement:
--   The Triv Order Tie Compare construction uses the is Clopen comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/LeastOrderBoundOfOrdTieTriv.lean#L19-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/LeastOrderBoundOfOrdTieTriv.lean#L19-L30

import Mathlib
import Definitions.hex_03.hex_9c.Def_Formalism_LocalToGlobal_ProjectiveLattices_HeightF1OfData
import Definitions.hex_77.hex_39.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_AgreementOfOrders
import Definitions.hex_7a.hex_12.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIdempotentSectionFamily
import Definitions.hex_65.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_FnFGFnTrdeg
import Definitions.hex_0b.hex_28.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_FiniteSupportAdmissible
import Definitions.hex_10.hex_09.Def_ReciprocityTheory_SemistableReduction_AlgAll
import Definitions.hex_30.hex_24.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LeastOrderBoundOfOrdTieTriv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TrivOrderTieCompare
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.T0
  Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.AgreementOfOrders
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l}

theorem GlobalTheory.TrivOrderTieCompare.isClopen_comp (Z : Comp Xo c) : IsClopen (Z : Set (Xo.XF c)) := by sorry
