-- Prove2me | Theorems.hex_bc.hex_1a.Thm_ReciprocityTheory_AnForm_R_IrreducibleComponentPreimages_fromSpec_specializes
-- name    : ReciprocityTheory.AnForm.R.IrreducibleComponentPreimages.fromSpec_specializes
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-25T09:32:50.418579+00:00
-- url     : https://prove2.me/theorems/bc1a37c3-183c-5153-b98d-0ed94a928675
-- title:
--   Irreducible Component Preimages: from Spec specializes
-- statement:
--   The Irreducible Component Preimages construction uses the from Spec specializes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/RegularLocalRings/ClosureFromSpecMemCompsH.lean#L90-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/RegularLocalRings/ClosureFromSpecMemCompsH.lean#L90-L92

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

theorem ReciprocityTheory.AnForm.R.IrreducibleComponentPreimages.fromSpec_specializes (hq : ParPrimes hU hy f q) (i : Fin n) : hU.fromSpec (q i) ⤳ y := by sorry
