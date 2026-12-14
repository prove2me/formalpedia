-- Prove2me | Theorems.hex_61.hex_40.Thm_CongruencyTURam_M03Row_writeDualGuestStmt_runs
-- name    : CongruencyTURam.M03Row.writeDualGuestStmt_runs
-- status  : Proved
-- author  : @kmehltretter82
-- created : 2026-12-14T21:16:38.725387+00:00
-- url     : https://prove2.me/theorems/6140bc11-3b00-5835-aa97-36a04f7e5888
-- title:
--   Verification of strided dual-LP guest serialization into CallS memory
-- statement:
--   Verifies writeDualGuestStmt, which serializes stdInput (boxA Apᵀ) (boxH Apᵀ (boxW u) Ud) (boxW (-hp)) directly into a strided CallS guest register region without materializing intermediate dual matrices.
-- source:
--   Auxiliary result for the Lean formalization of Lemma 25 in Nägele, Santiago and Zenklusen, Congruency-Constrained TU Problems Beyond the Bimodular Case, https://arxiv.org/abs/2109.03148v3. The implementation and its verification are original to this formalization.

import Mathlib
import Definitions.hex_3b.hex_0b.Def_CongruencyTU_Machine
import Definitions.hex_c8.hex_6a.Def_CongruencyTU_Instance
import Definitions.hex_9f.hex_46.Def_CongruencyTU_RamToolkit
import Definitions.hex_a9.hex_64.Def_CongruencyTU_M03Machine
import Definitions.hex_ab.hex_1d.Def_CongruencyTU_M03RowMath
import Definitions.hex_e5.hex_1a.Def_CongruencyTU_M03ValueSpec
import Definitions.hex_8a.hex_40.Def_CongruencyTU_M03RowRam

open Matrix CongruencyTU CongruencyTU.M03 CongruencyTURam CongruencyTURam.M03Layout CongruencyTURam.M03Row
set_option autoImplicit false

theorem CongruencyTURam.M03Row.writeDualGuestStmt_runs {B : ℤ} {k n : ℕ} {Y : RowLay k n}
    {callBase : ℕ} {Ap : Matrix (Fin Y.rp) (Fin Y.Np) ℤ} {hp : Fin Y.rp → ℤ} {u : Fin n → ℤ}
    {Ud : ℤ} {r : ℕ → ℤ}
    (hr : Bounded B r) (hc : RowConsts Y r) (h40 : r 40 = callBase) (h34 : r 34 = Ud)
    (hUd0 : 0 ≤ Ud)
    (hAp : MatAt r Y.baseAp 1 Ap) (hHp : ArrayAt r Y.baseHp 1 hp)
    (hU : ArrayAt r Y.baseU 1 u)
    (hCS : ArrayAt r Y.baseCS 1 (fun j : Fin Y.Np => ∑ l : Fin Y.rp, Ap l j))
    (hAp1 : ∀ l j, |Ap l j| ≤ 1)
    (hZeroSlot : ∀ m, 3 + Y.rd * Y.Nd + Y.rd + Y.Nd ≤ m → r (callBase + Y.stride * m) = 0)
    (hBaseHi : Y.base0 ≤ callBase) (hB0 : 0 ≤ B) (hB1 : (1 : ℤ) ≤ B)
    (hBaddr : (callBase : ℤ) + (Y.stride : ℤ) * (3 + Y.rd * Y.Nd + Y.rd + Y.Nd : ℕ) ≤ B)
    (hBhd : ∀ j : Fin n, |u j| + (Y.rp : ℤ) * Ud ≤ B)
    (hB2Ud : 2 * Ud ≤ B) (hBrpUd : (Y.rp : ℤ) * Ud ≤ B) :
    Runs (Bounded B) writeDualGuestStmt r
      (fun r' => Bounded B r' ∧
        CallS.Match Y.stride callBase r'
          (initState (stdInput (boxA Apᵀ) (boxH Apᵀ (boxW (k := k) u) Ud)
            (boxW (k := Y.Np) (-hp)))).reg ∧
        ∀ y, (y < 50 ∨ (61 < y ∧ ¬ CallS.InReg Y.stride callBase y)) → r' y = r y)
      (Y.rd * (Y.Nd * 22 + 28) + Y.Nd * 17 + 20) := by sorry
