-- Prove2me | Theorems.hex_5a.hex_0c.Thm_WeilConjectures_CurveTrace_Nonreduced_q2_component_open_sum_mono
-- name    : WeilConjectures.CurveTrace.Nonreduced.q2_component_open_sum_mono
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T02:30:11.020902+00:00
-- url     : https://prove2.me/theorems/5a0c51db-7564-53b1-a2f5-654aefc56065
-- title:
--   The sum of the component inclusions is a monomorphism
-- statement:
--   In the setting of `q2_component_open_sum_isIso_at`, the map $\bigoplus_i(jU_i)_!\mu_n\to j_!\mu_n$ is a monomorphism.
--   `q2OpenSheafMap u j n` is the inclusion $(ju)_!\mu_n\to j_!\mu_n$ of compactly supported Kummer coefficients along an open immersion $u$.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVIII, Lemma 1.1.4, p. 307. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_e2.hex_6c.Def_WeilConjectures_CurveTrace_Nonreduced_Q2OpenSheafMap

open WeilConjectures WeilConjectures.CurveTrace
open WeilConjectures.CurveTrace.Nonreduced
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Topology
open WeilConjectures.Etale

theorem WeilConjectures.CurveTrace.Nonreduced.q2_component_open_sum_mono {X P : Scheme.{0}} (j : X ⟶ P) [IsOpenImmersion j]
    [Fintype (irreducibleComponents X)] (U : irreducibleComponents X → X.Opens)
    (hU : ∀ i, (U i : Set X).Nonempty)
    (hSub : ∀ i, (U i : Set X) ⊆ (i : Set X))
    (n : ℕ) [∀ i, IsIso (muRestriction (U i).ι n)] :
    Mono (biproduct.desc (fun i => q2OpenSheafMap (U i).ι j n)) := by sorry
