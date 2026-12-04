-- Prove2me | Theorems.hex_68.hex_6a.Thm_Formalism_L2_Col_clPf_diag_mul
-- name    : Formalism.L2.Col.clPf_diag_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T00:27:26.258203+00:00
-- url     : https://prove2.me/theorems/686a4677-cff6-5e99-8b0c-7bedf188c925
-- title:
--   Col: cl Pf diag mul
-- statement:
--   The Col construction uses the cl Pf diag mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainLawPhiA.lean#L102-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainLawPhiA.lean#L102-L117

import Definitions.hex_dc.hex_b5.Def_Formalism_LocalToGlobal_Columns_ChainLawPhi
import Definitions.hex_3b.hex_d1.Def_Formalism_LocalToGlobal_Columns_StdBasisFlagSubmoduleOfBlockTriangular
import Definitions.hex_59.hex_c5.Def_Formalism_LocalToGlobal_Columns_ChainLawPhiA
import Theorems.hex_ec.hex_13.Thm_Formalism_G_LogP_hX1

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
variable {k : Type} [CommRing k] {k₀ rS r t : ℕ}

theorem Formalism.L2.Col.clPf_diag_mul (hr : k₀ + rS < r) {N : ℕ} (hrN : r ≤ N) {X Y : ℕ → ℕ → k} {p' : ℕ}
    (hX1 : ∀ p', p' < r → X p' p' = 1) (hY1 : ∀ p', p' < r → Y p' p' = 1)
    (hX : ∀ u, u < N → u ≠ p' → X p' u ≠ 0 → betaExponentOfRanks k₀ rS r t p' ≤ betaExponentOfRanks k₀ rS r t u)
    (hY : ∀ u, u < N → u ≠ p' → Y u p' ≠ 0 → betaExponentOfRanks k₀ rS r t u ≤ betaExponentOfRanks k₀ rS r t p') (hp' : p' < r) :
    clPfMul N X Y p' p' = 1 := by sorry
