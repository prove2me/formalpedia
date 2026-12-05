-- Prove2me | Theorems.hex_82.hex_f3.Thm_WeilConjectures_PoincareDuality_KummerRows_kummerH1_equiv
-- name    : WeilConjectures.PoincareDuality.KummerRows.kummerH1_equiv
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T19:20:40.368431+00:00
-- url     : https://prove2.me/theorems/82f34b7c-168b-522c-bfbc-e1c6680e22a5
-- title:
--   H¹ through a Kummer-type sequence
-- statement:
--   For a short exact sequence $0\to\mu\to S_2\to S_3\to0$ derived from multiplication by $n$, with $H^1(S_2)=0$, $H^1(\mu)$ is the kernel of the map $H^0(S_2)/n\to H^0(S_3)/n$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_19.hex_63.Def_WeilConjectures_PoincareDuality_CurveDualityKummerH1

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.PoincareDuality.KummerRows
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open WeilConjectures.Etale
universe u
variable {C : Type (u + 1)} [Category.{u} C] {J : GrothendieckTopology C}
  [HasSheafify J Ab.{u + 1}] [HasExt.{u + 1} (Sheaf J Ab.{u + 1})]
variable (S : ShortComplex (Sheaf J Ab.{u + 1})) (n : ℕ) [Mono (scalar n S.X₃)]
  (hS : S.ShortExact)
  {M : Sheaf J Ab.{u + 1}} (a : M ⟶ S.X₁) (ha : a ≫ scalar n S.X₁ = 0)
  (hM : (ShortComplex.mk a (scalar n S.X₁) ha).ShortExact)
include hS a ha hM

theorem WeilConjectures.PoincareDuality.KummerRows.kummerH1_equiv (hB : Subsingleton (S.X₂.H 1)) :
    Nonempty (M.H 1 ≃+ (mapMod n (Sheaf.H.map S.g 0)).ker) := by sorry
