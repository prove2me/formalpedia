-- Prove2me | Theorems.hex_72.hex_56.Thm_GlobalTheory_LevelHecke_AboveSum_smul_mem_ker
-- name    : GlobalTheory.LevelHecke.AboveSum.smul_mem_ker
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T03:31:03.353673+00:00
-- url     : https://prove2.me/theorems/725682c1-cea3-5fa9-8a87-82b0a09f1085
-- title:
--   Above Sum: smul mem ker
-- statement:
--   The Above Sum construction uses the smul mem ker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FinsumPairsAboveEqAffineHyperplane.lean#L16-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FinsumPairsAboveEqAffineHyperplane.lean#L16-L18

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

theorem GlobalTheory.LevelHecke.AboveSum.smul_mem_ker {res : R →+* k} {q : Pr R V k} {Λ : Submodule R V} (h : q.Ok res) (hk : q.IsKer Λ) {t : R}
    (ht : res t = 0) {e : V} (he : q.f e = 1) : t • e ∈ Λ := by sorry
