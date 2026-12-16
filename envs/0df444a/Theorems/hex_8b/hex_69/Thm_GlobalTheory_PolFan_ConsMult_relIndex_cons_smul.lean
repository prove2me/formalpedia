-- Prove2me | Theorems.hex_8b.hex_69.Thm_GlobalTheory_PolFan_ConsMult_relIndex_cons_smul
-- name    : GlobalTheory.PolFan.ConsMult.relIndex_cons_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T10:07:03.416691+00:00
-- url     : https://prove2.me/theorems/8b69a43b-0662-59d3-8deb-426466fe31a6
-- title:
--   Cons Mult: rel Index cons smul
-- statement:
--   The Cons Mult construction uses the rel Index cons smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CellMultiplicityPositiveCone.lean#L58-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CellMultiplicityPositiveCone.lean#L58-L108

import Mathlib
import Definitions.hex_98.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MultCellsAmong
import Definitions.hex_9c.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsBaryStageStart
import Definitions.hex_eb.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfToRealRel
import Definitions.hex_02.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSmoothAdmissibleFanOfCellMultOneCMField
import Definitions.hex_a1.hex_52.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CellMultiplicityPositiveCone
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan
noncomputable section
open GlobalTheory GlobalTheory.PolFan
open GlobalTheory.PolFan.ConsMult
variable {M : Type} [AddCommGroup M]

theorem GlobalTheory.PolFan.ConsMult.relIndex_cons_smul {p : ℕ} (v : M) (w : Fin p → M) (n : ℤ)
    (hli : LinearIndependent ℤ (Fin.cons v w : Fin (p + 1) → M)) :
    (Submodule.span ℤ (Set.range (Fin.cons (n • v) w : Fin (p + 1) → M))).toAddSubgroup.relIndex
      (Submodule.span ℤ (Set.range (Fin.cons v w : Fin (p + 1) → M))).toAddSubgroup = n.natAbs := by sorry
