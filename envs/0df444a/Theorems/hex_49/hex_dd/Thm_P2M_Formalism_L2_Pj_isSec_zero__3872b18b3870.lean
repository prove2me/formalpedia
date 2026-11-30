-- Prove2me | Theorems.hex_49.hex_dd.Thm_P2M_Formalism_L2_Pj_isSec_zero__3872b18b3870
-- name    : P2M_Formalism_L2_Pj_isSec_zero__3872b18b3870
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:08:48.404135+00:00
-- url     : https://prove2.me/theorems/49dd7b2b-17ed-4829-adee-106160ff1dad
-- title:
--   P2 M Formalism L2 Pj is Sec zero  3872b18b3870: P2 M Formalism L2 Pj is Sec zero  3872b18b3870
-- statement:
--   The P2 M Formalism L2 Pj is Sec zero  3872b18b3870 construction uses the P2 M Formalism L2 Pj is Sec zero  3872b18b3870 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/ZeroWeightAlgebraicPart.lean#L247-L249
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/ZeroWeightAlgebraicPart.lean#L247-L249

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

theorem P2M_Formalism_L2_Pj_isSec_zero__3872b18b3870 {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r) (la : Wt X.Ψ r) :
    X.IsSec la 0 := by sorry

alias «Formalism».«L2».«Pj».«isSec_zero'» := P2M_Formalism_L2_Pj_isSec_zero__3872b18b3870
