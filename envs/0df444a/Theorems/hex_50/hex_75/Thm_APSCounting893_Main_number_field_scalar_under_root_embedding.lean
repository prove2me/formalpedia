-- Prove2me | Theorems.hex_50.hex_75.Thm_APSCounting893_Main_number_field_scalar_under_root_embedding
-- name    : APSCounting893.Main.number_field_scalar_under_root_embedding
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T16:18:52.437999+00:00
-- url     : https://prove2.me/theorems/507567e3-ed7e-5a87-a06b-3c8f3c08d234
-- title:
--   Power-basis coefficient evaluation under a number-field root embedding
-- statement:
--   Let f be an irreducible rational polynomial and let beta be a complex root of f. Let K be the presented number field obtained by adjoining a root alpha of f. There is an injective ring homomorphism phi from K into the complex numbers such that
--   $$
--   \phi(\alpha)=\beta.
--   $$
--   For every finite rational coordinate list c, interpreted in the power basis of K, this homomorphism satisfies
--   $$
--   \phi\left(\sum_{i=0}^{|c|-1}c_i\alpha^i\right)
--   =\sum_{i=0}^{|c|-1}c_i\beta^i.
--   $$
--   The assertion applies to every coordinate list, without a degree or reduced-coordinate requirement. It identifies presented number-field scalar semantics with polynomial evaluation at any root of the defining polynomial, as required for coefficient lifting.
-- source:
--   Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, Remark 6.7, printed p. 27, irreducible defining polynomials and power-basis coordinates, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf. Compare AGS26 Lemma 6.8, printed p. 50, lifting number-field coefficients to a root parameter. The displayed homomorphism formula is the algebraic coefficient-evaluation step.

import Definitions.hex_53.hex_1e.Def_APSCounting893_Main_CircuitInputs
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.number_field_scalar_under_root_embedding
    (f : Polynomial ℚ) (hf : Irreducible f)
    (β : ℂ) (hβ : f.eval₂ (algebraMap ℚ ℂ) β=0) :
    ∃ φ : (CoefficientPresentation.number f hf).Field →+* ℂ,
      Function.Injective φ ∧
      φ (CoefficientPresentation.number f hf).generator=β ∧
      ∀ cs : List ℚ,
        φ ((CoefficientPresentation.number f hf).scalar cs)=
          ∑ i ∈ Finset.range cs.length,(cs[i]! : ℂ)*β^i := by sorry
