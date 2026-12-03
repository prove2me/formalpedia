-- Prove2me | Theorems.hex_55.hex_35.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwA_diag_gen
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.bwA_diag_gen
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T17:22:31.093173+00:00
-- url     : https://prove2.me/theorems/5535ff3d-8f12-5aeb-a7f7-3dc0af1714ef
-- title:
--   Local Lattice Bases: bw A diag gen
-- statement:
--   The Local Lattice Bases construction uses the bw A diag gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/BwAValIntegralNonneg.lean#L493-L536
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/BwAValIntegralNonneg.lean#L493-L536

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

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.bwA_diag_gen {K : Type} [Field K] {r n : ℕ} (hn : n ≤ r) (ν : Fin n → ℕ) (hν : Antitone ν) (hn0 : 0 < n)
    (w : List (Fin r × Fin r × ℕ)) (j : Fin r) (p : K) (hp : p ≠ 0) :
    ∃ e : ℕ, e ≤ ν ⟨0, hn0⟩ ∧
      p ^ ν ⟨0, hn0⟩ • Formalism.GradedWeylDivisibility.rowAct K (Matrix.diagonal (Function.update 1 j p⁻¹))
          (MvPolynomial.map (Int.castRingHom K) (Formalism.GradedWeylDivisibility.applyWord ℤ w (Formalism.GradedWeylDivisibility.hw ℤ hn ν))) =
        p ^ (ν ⟨0, hn0⟩ - e) • MvPolynomial.map (Int.castRingHom K) (Formalism.GradedWeylDivisibility.applyWord ℤ w (Formalism.GradedWeylDivisibility.hw ℤ hn ν)) := by sorry
