-- Prove2me | Theorems.hex_4a.hex_fd.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_prod4_0f1a3583b771
-- name    : P2M_Formalism_MainNotions_BridgeLemma__rows_prod4_0f1a3583b771
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:07:39.290889+00:00
-- url     : https://prove2.me/theorems/4afd3ad6-1be0-4961-8df5-2ac71ec10b83
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  rows prod4 0f1a3583b771: P2 M Formalism Main Notions Bridge Lemma  rows prod4 0f1a3583b771
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  rows prod4 0f1a3583b771 construction uses the P2 M Formalism Main Notions Bridge Lemma  rows prod4 0f1a3583b771 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsTrm.lean#L393-L397
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsTrm.lean#L393-L397

import Definitions.hex_8f.hex_06.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsDef
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_29.hex_ec.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsTrm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.HermitianLatticeCounting Formalism.MainNotions.BridgeLemma
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem P2M_Formalism_MainNotions_BridgeLemma__rows_prod4_0f1a3583b771 {ι : Type*} [Fintype ι] (a h c e : ι → ℝ) (T : ℝ) (n : ℕ) :
    ∏ τ, (a τ * h τ * c τ ^ n * T / e τ) =
      (∏ τ, a τ) * (∏ τ, h τ) * (∏ τ, c τ) ^ n * T ^ (Fintype.card ι) / ∏ τ, e τ := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«rows_prod4» := P2M_Formalism_MainNotions_BridgeLemma__rows_prod4_0f1a3583b771
