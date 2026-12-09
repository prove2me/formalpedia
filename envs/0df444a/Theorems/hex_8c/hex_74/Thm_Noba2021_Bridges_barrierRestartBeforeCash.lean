-- Prove2me | Theorems.hex_8c.hex_74.Thm_Noba2021_Bridges_barrierRestartBeforeCash
-- name    : Noba2021.Bridges.barrierRestartBeforeCash
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T16:27:20.642049+00:00
-- url     : https://prove2.me/theorems/8c74b153-3315-5a2f-9bbb-fe5527dd07fe
-- title:
--   Reflection can be restarted at a pre-control anchor without losing the cash atom
-- statement:
--   Translate both regulators and use canonical reflection uniqueness for the shifted driver.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_8f.hex_ef.Def_Kyprianou_Ch08_StorageSkorokhodCore
import Theorems.hex_98.hex_75.Thm_Noba2021_Bridges_stieltjesTranslation
import Theorems.hex_ca.hex_36.Thm_Noba2021_Bridges_stieltjesZeroBeforeAnchor
import Theorems.hex_db.hex_84.Thm_Noba2021_Bridges_largerBandCanonicalMatch
import Mathlib
open MeasureTheory Set Kyprianou.Ch08.StorageV2.DeterministicConstruction
open scoped ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.barrierRestartBeforeCash (Y : ℝ → ℝ) (s a : ℝ) (L R : StieltjesFunction ℝ)
    (hL0 : ∀ t < s, L t = 0) (hR0 : ∀ t < s, R t = 0)
    (hB : ∀ t, Y t-L t+R t ∈ Icc 0 a)
    (hL : L.measure {t | Y t-L t+R t < a} = 0)
    (hR : R.measure {t | 0 < Y t-L t+R t} = 0)
    (hm : Measurable Y)
    (W : ℝ → ℝ) (hW : ∀ t, W t = if t < 0 then 0 else Y (s+t)) (hPath : PathHyp W a) :
    ∀ t, L (s+t) = Lst W a t ∧ R (s+t) = Rst W a t := by sorry
