-- Prove2me | Theorems.hex_a2.hex_01.Thm_CrystallineSemistableComparison_Jump_corr_mat
-- name    : CrystallineSemistableComparison.Jump.corr_mat
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T05:03:18.429183+00:00
-- url     : https://prove2.me/theorems/a201609f-4b5e-560f-a2c8-aaaed9cb374b
-- title:
--   Jump: corr mat
-- statement:
--   The Jump construction uses the corr mat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/HodgeMatrices/HodgeMat.lean#L10-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/HodgeMatrices/HodgeMat.lean#L10-L19

import Mathlib
import Definitions.hex_9d.hex_f1.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_HTSpecAllHodge
import Definitions.hex_b8.hex_12.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeMatrices_HodgeMat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions.Loc GlobalTheory.HTLink
open CrystallineSemistableComparison CrystallineSemistableComparison.Jump

theorem CrystallineSemistableComparison.Jump.corr_mat {R m m' c c' I : Type*} [CommRing R] [Fintype m] [Fintype m'] [Fintype c] [Fintype c'] [Fintype I]
    [DecidableEq m] (Φ : Matrix m c R) (Φ' : Matrix m' c' R) (Ep : Matrix m' m R) (Hp : Matrix c' c R)
    (E : I → Matrix m' m R) (H : I → Matrix c' c R) (a : I → ℤ) (np : Ep * Φ = Φ' * Hp) (nt : ∀ i, E i * Φ = Φ' * H i)
    (L : Matrix m m' R) (hL : L * Ep = 1) (T : Matrix m m R) (T' : Matrix c c R)
    (hE : Ep * T = ∑ i, a i • E i) (hH : Hp * T' = ∑ i, a i • H i) : T * Φ = Φ * T' := by sorry
