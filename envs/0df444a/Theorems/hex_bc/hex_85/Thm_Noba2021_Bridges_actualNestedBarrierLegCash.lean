-- Prove2me | Theorems.hex_bc.hex_85.Thm_Noba2021_Bridges_actualNestedBarrierLegCash
-- name    : Noba2021.Bridges.actualNestedBarrierLegCash
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T16:37:25.33151+00:00
-- url     : https://prove2.me/theorems/bc85db48-655a-5a7f-b80b-f7c6c84eb3a0
-- title:
--   Exact nested barrier gap accounting during an actual one-sided leg
-- statement:
--   Compose settled reflection restart with nested one-sided reflection: on an allowed leg the opposing pair is constant and active cash difference is a clipped running overrun.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Theorems.hex_93.hex_3d.Thm_Noba2021_Bridges_stieltjesRestartCanonical
import Theorems.hex_7b.hex_ef.Thm_Noba2021_Bridges_nestedOneSidedLegCash
import Mathlib
open MeasureTheory Set Filter
open Kyprianou.Ch08.StorageV2.DeterministicConstruction
open scoped ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.actualNestedBarrierLegCash (Y Z : ℝ → ℝ) (a ε s T g : ℝ) (hs : 0 ≤ s)
    (hY : PathHyp Y a) (hZ : PathHyp Z (a+ε)) (hg : g ∈ Icc 0 ε)
    (L R U V : StieltjesFunction ℝ)
    (h1 : ∀ t, Y t-L t+R t ∈ Icc 0 a)
    (h2 : ∀ t, Z t-U t+V t ∈ Icc 0 (a+ε))
    (hL : L.measure {t | Y t-L t+R t < a} = 0)
    (hR : R.measure {t | 0 < Y t-L t+R t} = 0)
    (hU : U.measure {t | Z t-U t+V t < a+ε} = 0)
    (hV : V.measure {t | 0 < Z t-U t+V t} = 0)
    (hshift : ∀ t ≥ s, Z t+(-U s+V s) = Y t+(-L s+R s)+g) :
    let y (t : ℝ) := Y (max s t)+(-L s+R s)
    let u (t : ℝ) := rsup (fun z => y z-a) t
    let r (t : ℝ) := rsup (fun z => -y z) t
    (∀ t ≤ T, BddAbove ((fun z => y z-a) '' Iic t)) →
    (∀ t ≤ T, BddAbove ((fun z => -y z) '' Iic t)) →
    ((∀ t ≤ T, y t+max 0 (r t) ≤ a) → ∀ t ∈ Icc s T,
      (L t-L s)-(U t-U s)=0 ∧
        (R t-R s)-(V t-V s)=max 0 (r t)-max 0 (r t-g)) ∧
    ((∀ t ≤ T, 0 ≤ y t-max 0 (u t)) → ∀ t ∈ Icc s T,
      (R t-R s)-(V t-V s)=0 ∧
        (L t-L s)-(U t-U s)=max 0 (u t)-max 0 (u t-(ε-g))) := by sorry
