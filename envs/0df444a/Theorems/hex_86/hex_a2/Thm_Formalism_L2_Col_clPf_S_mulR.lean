-- Prove2me | Theorems.hex_86.hex_a2.Thm_Formalism_L2_Col_clPf_S_mulR
-- name    : Formalism.L2.Col.clPf_S_mulR
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T00:30:58.982794+00:00
-- url     : https://prove2.me/theorems/86a270c1-8516-56f5-9fd5-efa1a13e230c
-- title:
--   Col: cl Pf S mul R
-- statement:
--   The Col construction uses the cl Pf S mul R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainLawPhiA.lean#L256-L273
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainLawPhiA.lean#L256-L273

import Definitions.hex_dc.hex_b5.Def_Formalism_LocalToGlobal_Columns_ChainLawPhi
import Definitions.hex_3b.hex_d1.Def_Formalism_LocalToGlobal_Columns_StdBasisFlagSubmoduleOfBlockTriangular
import Definitions.hex_59.hex_c5.Def_Formalism_LocalToGlobal_Columns_ChainLawPhiA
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

theorem Formalism.L2.Col.clPf_S_mulR (hr : k₀ + rS < r) {N A : ℕ} (hrA : r ≤ A) (hAN : A ≤ N) {X K : ℕ → ℕ → k}
    (hX : clPfPat k₀ rS r t N A X) (hK : clPfPat k₀ rS r t A A K) :
    clPfS k₀ r (clPfMul A X K) = clPfS k₀ r X + clPfS k₀ r K := by sorry
