-- Prove2me | Theorems.hex_ba.hex_e7.Thm_CTT_extensional_lambda_computable
-- name    : CTT.extensional_lambda_computable
-- status  : Open
-- author  : @LG
-- created : 2026-12-06T17:13:06.177809+00:00
-- url     : https://prove2.me/theorems/bae77869-c8b9-5028-8851-09a64bbc8b7e
-- title:
--   Milestone 3: $\lambda$-definability is extensional (depends only on the graph)
-- statement:
--   **Milestone 3.** `CTT.ExtensionalPredicate LambdaComputable`: $\lambda$-definability satisfies the extensionality constraint required of any admissible candidate for the $\mathrm{Eff}$ parameter of the thesis schema — if $f$ and $g$ agree pointwise (same values where defined, same domain), then $f$ is $\lambda$-definable if and only if $g$ is, since any term computing $f$ also computes $g$.
--
--   This records that the schema's hypothesis is non-vacuous: a non-circular, independently-defined candidate satisfies it — and that intensional cheats (defining "effective" so that it depends on the presentation of a function) are excluded. Unproved formalization target here (`sorry`); the proof is immediate from the definition of `LambdaComputable`, which quantifies over inputs and outputs only.
-- source:
--   Direct consequence of the definition of lambda-definability (A. Church, "An unsolvable problem of elementary number theory", American Journal of Mathematics 58 (1936), 345-363, https://doi.org/10.2307/2371045.); the extensionality requirement is the non-circularity constraint of the schema.

import Mathlib
import Definitions.hex_98.hex_c7.Def_CTT_Effective
import Definitions.hex_91.hex_71.Def_CTT_Lambda

namespace CTT

/-- Lambda-definability is extensional: it depends only on the graph of the
partial function. -/
theorem extensional_lambda_computable :
    ExtensionalPredicate LambdaComputable := by
  sorry

end CTT
