-- Prove2me | Theorems.hex_cb.hex_9e.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_one_le_prod_5734c57ceb91
-- name    : P2M_Formalism_MainNotions_BridgeLemma__rows_one_le_prod_5734c57ceb91
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T14:59:56.999649+00:00
-- url     : https://prove2.me/theorems/cb9e73d4-8c66-5e41-849d-a7a26993032f
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  rows one le prod 5734c57ceb91: P2 M Formalism Main Notions Bridge Lemma  rows one le prod 5734c57ceb91
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  rows one le prod 5734c57ceb91 construction uses the P2 M Formalism Main Notions Bridge Lemma  rows one le prod 5734c57ceb91 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsTrm.lean#L209-L217
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsTrm.lean#L209-L217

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
variable {D : D7}

theorem P2M_Formalism_MainNotions_BridgeLemma__rows_one_le_prod_5734c57ceb91 {ι : Type*} (s : Finset ι) (f : ι → ℝ) (h : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«rows_one_le_prod» := P2M_Formalism_MainNotions_BridgeLemma__rows_one_le_prod_5734c57ceb91
