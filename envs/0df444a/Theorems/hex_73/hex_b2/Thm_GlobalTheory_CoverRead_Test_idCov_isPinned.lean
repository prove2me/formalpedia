-- Prove2me | Theorems.hex_73.hex_b2.Thm_GlobalTheory_CoverRead_Test_idCov_isPinned
-- name    : GlobalTheory.CoverRead.Test.idCov_isPinned
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T12:19:48.292482+00:00
-- url     : https://prove2.me/theorems/73b2d990-9abf-5f3e-8123-71c49f485a2e
-- title:
--   Test: id Cov is Pinned
-- statement:
--   The Test construction uses the id Cov is Pinned property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/CuspSubsetBaseForms.lean#L48-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/CuspSubsetBaseForms.lean#L48-L61

import Mathlib
import Definitions.hex_1c.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IntFormsSubset
import Definitions.hex_fd.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolSub0LeSpanRaw
import Definitions.hex_0a.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CuspSubsetBaseForms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CoverRead GlobalTheory.CoverRead.Test
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta
  Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj
open scoped TensorProduct
variable {D : D7} {T : CoreJ D} {j : ℕ} {σ : T.Q.c.F →+* ℂ}

theorem GlobalTheory.CoverRead.Test.idCov_isPinned (h : LawsJ T) (hj : Formalism.L2.Pj.InR D j) (hσ : GoodEmb T.Q.c σ) (nab : NabV (T.Q.Xo j) T.Q.c)
    (a : (D.host.E →+* ℂ) × ℕ → ℕ) (n : ℕ) : (idCov T j σ nab).IsPinned a n := by sorry
