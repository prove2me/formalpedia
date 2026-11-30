-- Prove2me | Theorems.hex_99.hex_ee.Thm_GroundTheory_PAdicHodge_hasseDeriv_map
-- name    : GroundTheory.PAdicHodge.hasseDeriv_map
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-24T23:46:59.081242+00:00
-- url     : https://prove2.me/theorems/99eef3d2-f7d1-47fe-9c78-c79c807eaf2b
-- title:
--   PAdic Hodge: hasse Deriv map
-- statement:
--   The PAdic Hodge construction uses the hasse Deriv map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/AxLemma.lean#L166-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/AxLemma.lean#L166-L169

import Mathlib
import Definitions.hex_e1.hex_ec.Def_GroundTheory_PAdicHodge_GaloisOnCp
import Definitions.hex_66.hex_0c.Def_GroundTheory_PAdicHodge_AxLemma
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.PAdicHodge
open Polynomial
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime] {K : IntermediateField ℚ_[p] (PadicAlgCl p)}

theorem GroundTheory.PAdicHodge.hasseDeriv_map {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (q : ℕ)
    (P : R[X]) : hasseDeriv q (P.map f) = (hasseDeriv q P).map f := by sorry
