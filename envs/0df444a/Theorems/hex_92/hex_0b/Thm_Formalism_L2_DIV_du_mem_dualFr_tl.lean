-- Prove2me | Theorems.hex_92.hex_0b.Thm_Formalism_L2_DIV_du_mem_dualFr_tl
-- name    : Formalism.L2.DIV.du_mem_dualFr_tl
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T06:41:19.52873+00:00
-- url     : https://prove2.me/theorems/920b3367-6608-4a87-8feb-402321f4f8a5
-- title:
--   DIV: du mem dual Fr tl
-- statement:
--   The DIV construction uses the du mem dual Fr tl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefficientsModP/TauLatticeLatticeHolds.lean#L272-L282
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefficientsModP/TauLatticeLatticeHolds.lean#L272-L282

import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_ff.hex_ee.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_LatticeBasisExistsHolds
import Definitions.hex_c2.hex_9d.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_TauLatticeLatticeHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField IsDedekindDomain
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
variable {E : Type} [Field E] [NumberField E]

theorem Formalism.L2.DIV.du_mem_dualFr_tl (φ : E →+* K) (L : Submodule (𝓞 E) (Fin n → E)) (ψ : Fin n → K) :
    ψ ∈ dualFr (du_tl φ L) ↔ ∀ x ∈ L, ψ ⬝ᵥ du_f φ x ∈ (1 : Submodule (𝓞 K) K) := by sorry
