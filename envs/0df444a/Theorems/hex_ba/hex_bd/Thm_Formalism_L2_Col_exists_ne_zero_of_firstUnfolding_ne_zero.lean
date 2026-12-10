-- Prove2me | Theorems.hex_ba.hex_bd.Thm_Formalism_L2_Col_exists_ne_zero_of_firstUnfolding_ne_zero
-- name    : Formalism.L2.Col.exists_ne_zero_of_firstUnfolding_ne_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-09T20:41:19.706908+00:00
-- url     : https://prove2.me/theorems/babd8835-7787-598e-8f87-ee4bb7b52ed2
-- title:
--   Col: exists ne zero of first Unfolding ne zero
-- statement:
--   The Col construction uses the exists ne zero of first Unfolding ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ExistsNeZeroOfFirstUnfoldingNeZero.lean#L64-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ExistsNeZeroOfFirstUnfoldingNeZero.lean#L64-L70

import Definitions.hex_53.hex_ff.Def_Formalism_LocalToGlobal_Columns_ChainTwAux
import Definitions.hex_17.hex_67.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_KerHypAll
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_91.hex_86.Def_Formalism_LocalToGlobal_Columns_ExistsNeZeroOfFirstUnfoldingNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {P : HeightOneSpectrum (𝓞 E)}

theorem Formalism.L2.Col.exists_ne_zero_of_firstUnfolding_ne_zero {n' c' n c : ℕ} (psi : E → K) (vals : Finset E) (wt : K) (Φ : Loc.SF E K (n' + c') (n + c))
    (xj : (Fin n' → E) →ₗ[E] (Fin n → E)) (h : Loc.E1 (n' := n') (c' := c') (n := n) (c := c) psi vals wt Φ xj ≠ 0) : ∃ x, Φ x ≠ 0 := by sorry
