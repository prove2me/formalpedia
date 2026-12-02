-- Prove2me | Theorems.hex_68.hex_5a.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwA_ten_intSpan
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.bwA_ten_intSpan
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T09:41:23.557209+00:00
-- url     : https://prove2.me/theorems/685a7687-5733-579f-b7bd-c494c8fa5cb1
-- title:
--   Local Lattice Bases: bw A ten int Span
-- statement:
--   The Local Lattice Bases construction uses the bw A ten int Span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/BwAValIntegralNonneg.lean#L667-L724
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/BwAValIntegralNonneg.lean#L667-L724

import Definitions.hex_84.hex_12.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_LatticeInclusionOfSubIntegral
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_15.hex_d3.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_BwAValIntegralNonneg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms NumberField
variable (D : D7) (u : D.what₂.Word)
open Classical

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.bwA_ten_intSpan (D : D7) (w : D.what₂.places.Pl) {N : ℕ} (lam : D.what₂.Tau → DomWeight N) (τv : D.what₂.Tau)
    (f : D.what₂.Tau → MvPolynomial (Fin N × Fin N) ℤ) (hf : ∀ τ, f τ ∈ delSq ℤ N (lam τ))
    (q : MvPolynomial (Fin N × Fin N) ℂ) (hq : q ∈ bwA_span (bwA_Ow D w) le_rfl (lam τv).natW)
    (r : D.what₂.LL) (hr : r ∈ intW D.what₂.places w) :
    D.what₂.embLL r • Formalism.L2.Forms.ten (Function.update (fun τ => MvPolynomial.map (Int.castRingHom ℂ) (f τ)) τv q) ∈
      Formalism.L2.Forms.IntSpan D w lam := by sorry
