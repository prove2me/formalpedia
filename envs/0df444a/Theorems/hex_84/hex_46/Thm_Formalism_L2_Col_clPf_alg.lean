-- Prove2me | Theorems.hex_84.hex_46.Thm_Formalism_L2_Col_clPf_alg
-- name    : Formalism.L2.Col.clPf_alg
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T00:31:07.50483+00:00
-- url     : https://prove2.me/theorems/844665a0-3ba2-5816-9d2d-a2fdecd9d7ad
-- title:
--   Col: cl Pf alg
-- statement:
--   The Col construction uses the cl Pf alg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainLawPhiA.lean#L422-L424
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainLawPhiA.lean#L422-L424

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

theorem Formalism.L2.Col.clPf_alg {K : Type} [Field K] (a b c pg px pc tg tx tc u : K) (hu : u ≠ 0) :
    a * b * c * (pg * px * pc) * (tg * tx * tc)⁻¹ = a * (pg * u) * (tg * u)⁻¹ * (c * pc * tc⁻¹) * (b * px * tx⁻¹) := by sorry
