-- Prove2me | Theorems.hex_af.hex_5a.Thm_Formalism_L2_Pj_frAt_of_mem
-- name    : Formalism.L2.Pj.frAt_of_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T22:25:14.162667+00:00
-- url     : https://prove2.me/theorems/af5a48eb-2e59-5bab-bca0-6f25beac021e
-- title:
--   Pj: fr At of mem
-- statement:
--   The Pj construction uses the fr At of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/ZeroWeightAlgebraicPart.lean#L39-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/ZeroWeightAlgebraicPart.lean#L39-L42

import Definitions.hex_a9.hex_df.Def_Formalism_LocalToGlobal_ProjectiveLattices_TieReadingOf
import Definitions.hex_4d.hex_15.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspMulOf
import Definitions.hex_6b.hex_af.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoStatementPfS
import Definitions.hex_90.hex_9f.Def_Formalism_LocalToGlobal_ProjectiveLattices_ZeroWeightAlgebraicPart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
variable {D : D7} {T : Top D}

theorem Formalism.L2.Pj.frAt_of_mem {j : ℕ} {k : (T.U j T.σ₀).Comp} (x₀ : Frame ((T.U j T.σ₀).X k).Ψ D.R.r)
    {x : Frame ((T.U j T.σ₀).X k).Ψ D.R.r} (hx : x ∈ ((T.U j T.σ₀).X k).dom) : frAt x₀ x = x := by sorry
