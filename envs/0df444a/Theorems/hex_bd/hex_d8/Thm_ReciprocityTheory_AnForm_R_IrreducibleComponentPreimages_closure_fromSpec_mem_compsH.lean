-- Prove2me | Theorems.hex_bd.hex_d8.Thm_ReciprocityTheory_AnForm_R_IrreducibleComponentPreimages_closure_fromSpec_mem_compsH
-- name    : ReciprocityTheory.AnForm.R.IrreducibleComponentPreimages.closure_fromSpec_mem_compsH
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T16:39:54.897243+00:00
-- url     : https://prove2.me/theorems/bdd8e8e2-0bc7-4b9a-a538-71a5c9bcffb6
-- title:
--   Irreducible Component Preimages: closure from Spec mem comps H
-- statement:
--   The Irreducible Component Preimages construction uses the closure from Spec mem comps H property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/RegularLocalRings/ClosureFromSpecMemCompsH.lean#L94-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/RegularLocalRings/ClosureFromSpecMemCompsH.lean#L94-L122

import Definitions.hex_34.hex_dc.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_PreMemIrreducibleComponents
import Definitions.hex_78.hex_46.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ClosureFromSpecMemCompsH
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.R ReciprocityTheory.AnForm.R.IrreducibleComponentPreimages
open AlgebraicGeometry CategoryTheory TopologicalSpace
variable {W : Scheme.{0}}
variable {Z : W.IdealSheafData} {U : W.Opens} {hU : IsAffineOpen U} {y : W} {hy : y ∈ U} {n : ℕ}
  {f : Fin n → Γ(W, U)} {J : Finset (Fin n)} {q : Fin n → PrimeSpectrum Γ(W, U)}

theorem ReciprocityTheory.AnForm.R.IrreducibleComponentPreimages.closure_fromSpec_mem_compsH (hq : ParPrimes hU hy f q)
    (hZU : Z.ideal ⟨U, hU⟩ = Ideal.span {∏ i ∈ J, f i}) {i : Fin n} (hi : i ∈ J) :
    closure {hU.fromSpec (q i)} ∈ compsH (Z.support : Set W) := by sorry
