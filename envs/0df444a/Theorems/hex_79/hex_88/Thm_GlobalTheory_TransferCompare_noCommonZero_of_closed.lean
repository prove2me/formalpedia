-- Prove2me | Theorems.hex_79.hex_88.Thm_GlobalTheory_TransferCompare_noCommonZero_of_closed
-- name    : GlobalTheory.TransferCompare.noCommonZero_of_closed
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T22:34:54.880779+00:00
-- url     : https://prove2.me/theorems/7988964a-323f-5a62-8f4a-b0cbcb0ebe49
-- title:
--   Transfer Compare: no Common Zero of closed
-- statement:
--   The Transfer Compare construction uses the no Common Zero of closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/NoCommonZeroIffOfSec.lean#L122-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/NoCommonZeroIffOfSec.lean#L122-L140

import Mathlib
import Definitions.hex_e8.hex_51.Def_Formalism_LocalToGlobal_ProjectiveLattices_RegPFree
import Definitions.hex_94.hex_d8.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameCharts
import Definitions.hex_27.hex_d1.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_OrderValuation
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_b6.hex_be.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnitIndepOfCharts
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_94.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsFramedPointBaseChangeAlgebraMap
import Definitions.hex_6b.hex_63.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FramedPointReducedFromTestRingStatement
import Definitions.hex_e0.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ChartCoverFOfSectionBaseChangeStatement
import Definitions.hex_e3.hex_06.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NoCommonZeroIffOfSec
import Theorems.hex_be.hex_3f.Thm_Formalism_L2_PjFree_isVal_valSet
import Theorems.hex_26.hex_9a.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_ordVal_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TransferCompare
open Formalism.L2.Pj NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.L2.PjFree (valSet algCls cusp Unf regular₂ trivSet isVal_valSet DomWt)
open GlobalTheory.IndefiniteRowSideFullHecke.UnusedSlot36 (algVal allVal ordVal Comb LeastLe Transfer TransferAt TransferInt TransferComb TransferLeast
  ordVal_smul)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
variable (Xo c)
variable {Xo c}

theorem GlobalTheory.TransferCompare.noCommonZero_of_closed
    (hW : EvalWD (K := c.F) (fun S _ _ => FrPt Xo c S) (fun φ y z => FrMap φ y z)) (hB : GlobalTheory.Reg.FrBC Xo c)
    {m : ℕ} {w : Fin m → Rul Xo c}
    (hw : ∀ k, IsNatural (K := c.F) (fun S _ _ => FrPt Xo c S) (fun φ y z => FrMap φ y z) (w k))
    (h : Formalism.L2.PjFree.NoCommonZero Xo c w) : GlobalTheory.IndefiniteRowSideFullHecke.UnusedSlot36.NoCommonZero w := by sorry
