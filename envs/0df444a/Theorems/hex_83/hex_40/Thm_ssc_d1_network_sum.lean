-- Prove2me | Theorems.hex_83.hex_40.Thm_ssc_d1_network_sum
-- name    : ssc_d1_network_sum
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:58:11.281946+00:00
-- url     : https://prove2.me/theorems/8340b7b8-e504-5166-974c-4032cf8aa2fa
-- title:
--   Depth-first accumulation of actual child network contractions
-- statement:
--   At each mode tuple the depth-first accumulator multiplies the true ordered child network contractions. Replacing each group value by this child contraction preserves the full weighted sum.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Appendix D, child recursion identity. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_57.hex_e5.Def_SscChildNetwork

theorem ssc_d1_network_sum {K R : Type} [Fintype K] [DecidableEq K] [CommRing R] {n a r l h : ℕ}
    (L : Ssc.D1.TileLayout K n a r) (injective : Function.Injective L.place) (p : ℕ)
    (W : Fin n → Fin n → R) (Q : Fin n → L.Addresses → ℕ → R)
    (off : ∀ e j, (L.place e).1≠(L.place j).1 → W e j=0)
    (support : ∀ e t, (L.place e).1≠t.1 → ∀ b, Q e t b=0)
    (lv : Fin l → Fin r) (rv : Fin h → Fin r) (lp : Fin l → List (Fin n)) (rp : Fin h → List (Fin n))
    (left : ∀ v, ∀ e∈lp v, L.rowSide e=lv v) (right : ∀ v, ∀ e∈rp v, L.colSide e=rv v)
    (le : Fin l → List Bool → R) (re : Fin h → List Bool → R) :
    L.childSum p W Q (Ssc.D1.retainedEntry L.rowSide L.colSide lv rv lp rp le re) =
      L.networkSum p W Q lv rv lp rp left right le re := by sorry
