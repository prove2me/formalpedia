-- Prove2me | Theorems.hex_78.hex_ce.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_prod5_e6cf3755a697
-- name    : P2M_Formalism_MainNotions_BridgeLemma__rows_prod5_e6cf3755a697
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:01:07.812138+00:00
-- url     : https://prove2.me/theorems/78ce87f4-fe8e-58db-b95f-825efccdf4d6
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  rows prod5 e6cf3755a697: P2 M Formalism Main Notions Bridge Lemma  rows prod5 e6cf3755a697
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  rows prod5 e6cf3755a697 construction uses the P2 M Formalism Main Notions Bridge Lemma  rows prod5 e6cf3755a697 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsTrm.lean#L403-L406
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsTrm.lean#L403-L406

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

theorem P2M_Formalism_MainNotions_BridgeLemma__rows_prod5_e6cf3755a697 {ι : Type*} [Fintype ι] (l p t a s : ι → ℝ) (n : ℕ) :
    ∏ τ, (l τ * p τ ^ 2 * (t τ)⁻¹ * a τ ^ n * s τ) =
      (∏ τ, l τ) * (∏ τ, p τ) ^ 2 * (∏ τ, t τ)⁻¹ * (∏ τ, a τ) ^ n * ∏ τ, s τ := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«rows_prod5» := P2M_Formalism_MainNotions_BridgeLemma__rows_prod5_e6cf3755a697
