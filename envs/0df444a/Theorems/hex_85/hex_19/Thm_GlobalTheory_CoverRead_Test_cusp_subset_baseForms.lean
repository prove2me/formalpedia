-- Prove2me | Theorems.hex_85.hex_19.Thm_GlobalTheory_CoverRead_Test_cusp_subset_baseForms
-- name    : GlobalTheory.CoverRead.Test.cusp_subset_baseForms
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T12:19:32.488407+00:00
-- url     : https://prove2.me/theorems/85193a99-d67a-5e7c-8186-bda5fbd153e2
-- title:
--   Test: cusp subset base Forms
-- statement:
--   The Test construction uses the cusp subset base Forms property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/CuspSubsetBaseForms.lean#L102-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/CuspSubsetBaseForms.lean#L102-L104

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

theorem GlobalTheory.CoverRead.Test.cusp_subset_baseForms (hσ : GoodEmb T.Q.c σ) (a : (D.host.E →+* ℂ) × ℕ → ℕ) (n : ℕ) :
    T.phiJ j σ a '' (T.cuspA j a n : Set (T.R j)) ⊆ baseForms T j σ a n := by sorry
