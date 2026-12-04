-- Prove2me | Theorems.hex_cd.hex_fa.Thm_Formalism_L2_Col_clPf_top_mul
-- name    : Formalism.L2.Col.clPf_top_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T00:28:07.199523+00:00
-- url     : https://prove2.me/theorems/cdfa1fad-68bd-5e87-b39c-22b3721ccf56
-- title:
--   Col: cl Pf top mul
-- statement:
--   The Col construction uses the cl Pf top mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainLawPhiA.lean#L371-L374
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainLawPhiA.lean#L371-L374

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

theorem Formalism.L2.Col.clPf_top_mul (A : ℕ) (X Y : ℕ → ℕ → k) : clPfTop A (clPfMul A X Y) = clPfTop A X * clPfTop A Y := by sorry
