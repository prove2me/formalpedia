-- Prove2me | Theorems.hex_8c.hex_e9.Thm_WeilConjectures_TraceFormula_Finiteness_isIso_relFrob
-- name    : WeilConjectures.TraceFormula.Finiteness.isIso_relFrob
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T19:07:08.568167+00:00
-- url     : https://prove2.me/theorems/8ce9133f-a13d-5765-9d06-edc08aca5772
-- title:
--   The relative Frobenius of an étale morphism is an isomorphism
-- statement:
--   For an étale $e:U\to S$ over $\mathbb F_p$ with $N$-th Frobenii $F_U$, $F_S$, the relative Frobenius $U\to U\times_{S,F_S}S$ induced by $F_U$ and $e$ is an isomorphism.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_7a.hex_3e.Def_WeilConjectures_TraceFormula_FinitenessRadicialFrob

open WeilConjectures WeilConjectures.TraceFormula
open WeilConjectures.TraceFormula.Finiteness
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
universe u
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
variable (p : ℕ) [Fact p.Prime]
variable {p}

theorem WeilConjectures.TraceFormula.Finiteness.isIso_relFrob {N : ℕ} {U S : Scheme.{0}} (e : U ⟶ S) [Etale e]
    {fS : S ⟶ Spec (.of (ZMod p))} {FU : U ⟶ U} {FS : S ⟶ S} (hU : IsFrobPow p N (e ≫ fS) FU)
    (hS : IsFrobPow p N fS FS) :
    IsIso (pullback.lift FU e (frob_naturality e rfl hU hS) : U ⟶ pullback e FS) := by sorry
