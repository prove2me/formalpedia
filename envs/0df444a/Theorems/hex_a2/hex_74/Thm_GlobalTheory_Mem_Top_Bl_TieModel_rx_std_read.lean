-- Prove2me | Theorems.hex_a2.hex_74.Thm_GlobalTheory_Mem_Top_Bl_TieModel_rx_std_read
-- name    : GlobalTheory.Mem.Top.Bl.TieModel.rx_std_read
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T14:48:04.774685+00:00
-- url     : https://prove2.me/theorems/a274c346-e7ac-5be2-89e4-5eff7a34ab87
-- title:
--   Tie Model: rx std read
-- statement:
--   The Tie Model construction uses the rx std read property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExistsUniqueIsCrd.lean#L242-L254
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExistsUniqueIsCrd.lean#L242-L254

import Mathlib
import Definitions.hex_d7.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MovedReadingSameMapsBaseReadingAgrees
import Definitions.hex_ba.hex_1d.Def_Formalism_LocalToGlobal_Columns_InvariantSubspaceCoordsX
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_2c.hex_16.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EventuallyCongOne
import Definitions.hex_63.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HcParameterEAddHalfShiftLeBSucc
import Definitions.hex_b8.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsUniqueIsCrd
import Theorems.hex_3d.hex_b3.Thm_Formalism_L2_Col_mtildeKOk
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.Top.Bl.TieModel
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.Mem GlobalTheory.Mem.Col2 NumberField IsDedekindDomain Formalism.L2.DIV Formalism.L2.Col
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links
set_option maxHeartbeats 2000000

theorem GlobalTheory.Mem.Top.Bl.TieModel.rx_std_read {K : Ctx} {B : Base} {f : Fr B.toPre} {T : TwDat B} {w : ColW B f T} {Z : w.Lt} {Wt : Set B.places.Pl}
    {p0 : BaseLevelRowSide (w.D Z)} {t : RowsT K w Z Wt p0} (x : RXs t) :
    ∃ c : VV B.LL B.wts.sgTrue → t.r.z.R.cX.W, ∀ (h : Bridge.Gf (w.st Z).toD7.sp.X'), ∃ y : UAd B.sp.cm (B.R.N B.R.m - 1),
      ∀ (s : R3.TupU w.I (R3.usedOf w.I T Wt)) (φ : (mtildeKGSD (Pr := B.primes w.px) B.wts w.I.Ch w.I.sel s.1).EqFun),
        t.r.z.R.B.jR s ((mtildeKGSD (Pr := B.primes w.px) B.wts w.I.Ch w.I.sel s.1).res (mtildeKOk _ _ _ _ t.hX) φ) h =
          c (φ.1 (decoPt (F := B.fields.F) (E := B.fields.E) B.sp.cm _ ∅ (rowSG (B.primes w.px) w.I.sel s.1) (QuotientGroup.mk y))) := by sorry
