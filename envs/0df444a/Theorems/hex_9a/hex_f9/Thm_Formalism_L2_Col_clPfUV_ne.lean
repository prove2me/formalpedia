-- Prove2me | Theorems.hex_9a.hex_f9.Thm_Formalism_L2_Col_clPfUV_ne
-- name    : Formalism.L2.Col.clPfUV_ne
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T00:29:24.054376+00:00
-- url     : https://prove2.me/theorems/9af97377-9704-598f-a8d6-e8bc56be3434
-- title:
--   Col: cl Pf UV ne
-- statement:
--   The Col construction uses the cl Pf UV ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainLawPhiA.lean#L414-L417
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainLawPhiA.lean#L414-L417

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

theorem Formalism.L2.Col.clPfUV_ne {K : Type} [Field K] (χ : kˣ →* Kˣ) {a : k} (h : IsUnit a) : clPfUV χ a ≠ 0 := by sorry
