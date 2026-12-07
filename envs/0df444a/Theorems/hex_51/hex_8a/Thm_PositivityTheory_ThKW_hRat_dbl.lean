-- Prove2me | Theorems.hex_51.hex_8a.Thm_PositivityTheory_ThKW_hRat_dbl
-- name    : PositivityTheory.ThKW.hRat_dbl
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T15:28:55.778144+00:00
-- url     : https://prove2.me/theorems/518a44e1-3c9c-5a2c-b442-d4be4d9d71f7
-- title:
--   Th KW: h Rat dbl
-- statement:
--   The Th KW construction uses the h Rat dbl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/WeilPairs/RowsStackRight.lean#L199-L204
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/WeilPairs/RowsStackRight.lean#L199-L204

import Definitions.hex_37.hex_8a.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_LatH
import Definitions.hex_8d.hex_8a.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_WeilPairData_ImportsAlt
import Definitions.hex_06.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsDualFamilySelfDualHermitianSpace
import Definitions.hex_1e.hex_dd.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_RowsStackRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.IndefR.DatumF GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.WeilM
open PositivityTheory PositivityTheory.ThKW
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {nS nT : ℕ} {JS : Matrix (Fin nS) (Fin nS) E} {JT : Matrix (Fin nT) (Fin nT) E} {ξ₀ : E}

theorem PositivityTheory.ThKW.hRat_dbl (x y : Matrix (Fin (nT + nT)) (Fin nS) E) :
    hRatF σ JS (GlobalTheory.WeilSchrodinger.DblTargetF.dblG JT) x y =
      hRatF σ JS JT (rowsL (Fin.castAdd nT) x) (rowsL (Fin.castAdd nT) y) -
        hRatF σ JS JT (rowsL (Fin.natAdd nT) x) (rowsL (Fin.natAdd nT) y) := by sorry
