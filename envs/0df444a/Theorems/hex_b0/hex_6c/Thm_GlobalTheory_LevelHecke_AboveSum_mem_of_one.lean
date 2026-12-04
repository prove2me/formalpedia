-- Prove2me | Theorems.hex_b0.hex_6c.Thm_GlobalTheory_LevelHecke_AboveSum_mem_of_one
-- name    : GlobalTheory.LevelHecke.AboveSum.mem_of_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T20:45:54.61202+00:00
-- url     : https://prove2.me/theorems/b06c4bcc-05c9-5bfe-9640-21e049469d40
-- title:
--   Above Sum: mem of one
-- statement:
--   The Above Sum construction uses the mem of one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FinsumPairsAboveEqAffineHyperplane.lean#L11-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FinsumPairsAboveEqAffineHyperplane.lean#L11-L14

import Mathlib
import Definitions.hex_36.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GlESymmApply
import Definitions.hex_23.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinsumPairsAboveEqAffineHyperplane
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.L2.Forms Formalism.UG Formalism.L2.GlobalTheoryTheory.LocalLatticeBases NumberField IsDedekindDomain Matrix GlobalTheory.LevelHecke
open scoped TensorProduct
open GlobalTheory GlobalTheory.LevelHecke GlobalTheory.LevelHecke.AboveSum
variable {R V k : Type} [CommRing R] [AddCommGroup V] [Module R V] [Field k]

theorem GlobalTheory.LevelHecke.AboveSum.mem_of_one {res : R →+* k} {q : Pr R V k} (h : q.Ok res) {e : V} (he : q.f e = 1) : e ∈ q.L := by sorry
