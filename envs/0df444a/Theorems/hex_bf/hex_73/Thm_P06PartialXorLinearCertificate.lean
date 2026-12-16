-- Prove2me | Theorems.hex_bf.hex_73.Thm_P06PartialXorLinearCertificate
-- name    : P06PartialXorLinearCertificate
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-16T05:57:28.434963+00:00
-- url     : https://prove2.me/theorems/bf731171-f823-54ea-b622-30b6a22e18d9
-- title:
--   Degree-one IPS refutation iff the complete selected-block equations are inconsistent
-- statement:
--   For a finite family of nonempty-support XOR blocks whose distinct supports intersect in at most one variable, choose any subset of each block's canonical violating truth-table rows. Build the clause-failure sources from those choices, retain repeated clauses as repeated list occurrences, and include the formal Boolean generators X_i² − X_i. A source-zero IPS refutation exists exactly when the complete equations of the blocks whose entire canonical violation tables were selected are inconsistent, where the certificate polynomial has total degree at most one in all original x and source Y variables, measured before substitution. This semantic certificate condition is proved equivalent to a constant-coefficient linear combination of the sources equal to one.
-- source:
--   P06-06:20261215T223533Z:01

import Definitions.hex_48.hex_ae.Def_P06PartialXor
open Definitions.Def_P06PartialXor

theorem P06PartialXorLinearCertificate {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (S : P06PartialXor ι κ) :
    HasDegreeOneSourceZeroRefutation (ipsSources (selectedClauseList S)) ↔
      completeBlocksInconsistent S := by sorry
