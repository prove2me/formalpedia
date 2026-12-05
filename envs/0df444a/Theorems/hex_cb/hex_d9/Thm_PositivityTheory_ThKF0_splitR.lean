-- Prove2me | Theorems.hex_cb.hex_d9.Thm_PositivityTheory_ThKF0_splitR
-- name    : PositivityTheory.ThKF0.splitR
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T23:22:27.932639+00:00
-- url     : https://prove2.me/theorems/cbd99fe9-40f2-5250-9d42-2422180670e1
-- title:
--   Th KF0: split R
-- statement:
--   The Th KF0 construction uses the split R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/EvFrame.lean#L21-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/EvFrame.lean#L21-L29

import Definitions.hex_f4.hex_a8.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_EvModel
import Definitions.hex_0b.hex_81.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_EvFrame
import Theorems.hex_7a.hex_5a.Thm_GlobalTheory_GaugeEx_HermMod_Scales_id
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open PositivityTheory PositivityTheory.ThKF0
open PositivityTheory.Mix.Adapt
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (c : S →ₐ[R] S) {α β : Type} [Fintype α] [Fintype β]

theorem PositivityTheory.ThKF0.splitR (hc : ∀ z, c (c z) = z) {J : Matrix α α S} (hJ : ∀ i j, c (J j i) = 1 * J i j) (J' : Matrix β β S)
    (z z' : Matrix α (β ⊕ Fin 2) S) : hTens c J (Matrix.fromBlocks J' 0 0 !![0, 1; -1, 0]) z z' =
      (fun i => z i (.inr 1)) ⬝ᵥ DR c J z' - c ((fun i => z' i (.inr 1)) ⬝ᵥ DR c J z) +
        hTens c J J' (z.submatrix id .inl) (z'.submatrix id .inl) := by sorry
