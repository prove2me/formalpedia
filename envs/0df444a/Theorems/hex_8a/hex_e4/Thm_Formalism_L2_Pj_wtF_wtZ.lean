-- Prove2me | Theorems.hex_8a.hex_e4.Thm_Formalism_L2_Pj_wtF_wtZ
-- name    : Formalism.L2.Pj.wtF_wtZ
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T22:25:14.437349+00:00
-- url     : https://prove2.me/theorems/8ae44f6c-acab-563e-a6c9-806ede61dfbe
-- title:
--   Pj: wt F wt Z
-- statement:
--   The Pj construction uses the wt F wt Z property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/ZeroWeightAlgebraicPart.lean#L269-L273
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/ZeroWeightAlgebraicPart.lean#L269-L273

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

theorem Formalism.L2.Pj.wtF_wtZ {j : ℕ} (k : (T.U j T.σ₀).Comp) (a : (D.host.E →+* ℂ) × ℕ → ℕ) (n : ℕ) :
    wtF k (wtZ a n) = laU (T.U j T.σ₀) a n k := by sorry
