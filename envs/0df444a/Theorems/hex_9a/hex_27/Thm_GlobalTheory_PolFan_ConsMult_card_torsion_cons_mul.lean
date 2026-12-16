-- Prove2me | Theorems.hex_9a.hex_27.Thm_GlobalTheory_PolFan_ConsMult_card_torsion_cons_mul
-- name    : GlobalTheory.PolFan.ConsMult.card_torsion_cons_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T10:11:08.960597+00:00
-- url     : https://prove2.me/theorems/9a275534-b246-5ac3-b49a-c4a2233e9939
-- title:
--   Cons Mult: card torsion cons mul
-- statement:
--   The Cons Mult construction uses the card torsion cons mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CellMultiplicityPositiveCone.lean#L110-L192
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CellMultiplicityPositiveCone.lean#L110-L192

import Mathlib
import Definitions.hex_98.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MultCellsAmong
import Definitions.hex_9c.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsBaryStageStart
import Definitions.hex_eb.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfToRealRel
import Definitions.hex_02.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSmoothAdmissibleFanOfCellMultOneCMField
import Definitions.hex_a1.hex_52.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CellMultiplicityPositiveCone
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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

theorem GlobalTheory.PolFan.ConsMult.card_torsion_cons_mul {p : ℕ} (v β : M) (w : Fin p → M) (k a : ℤ) (b : Fin p → ℤ) (hk : k ≠ 0) (ha : a ≠ 0)
    (hli : LinearIndependent ℤ (Fin.cons v w : Fin (p + 1) → M)) (hrel : k • β = a • v + ∑ i, b i • w i) :
    k.natAbs * Nat.card (Submodule.torsion ℤ (M ⧸ Submodule.span ℤ (Set.range (Fin.cons β w : Fin (p + 1) → M)))) =
      a.natAbs * Nat.card (Submodule.torsion ℤ (M ⧸ Submodule.span ℤ (Set.range (Fin.cons v w : Fin (p + 1) → M)))) := by sorry
