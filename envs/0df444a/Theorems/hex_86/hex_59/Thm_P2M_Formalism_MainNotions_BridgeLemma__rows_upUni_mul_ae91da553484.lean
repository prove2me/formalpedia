-- Prove2me | Theorems.hex_86.hex_59.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_upUni_mul_ae91da553484
-- name    : P2M_Formalism_MainNotions_BridgeLemma__rows_upUni_mul_ae91da553484
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T11:19:41.389909+00:00
-- url     : https://prove2.me/theorems/8659d9c2-ae9f-5f7f-a926-1ea486da1f2a
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  rows up Uni mul ae91da553484: P2 M Formalism Main Notions Bridge Lemma  rows up Uni mul ae91da553484
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  rows up Uni mul ae91da553484 construction uses the P2 M Formalism Main Notions Bridge Lemma  rows up Uni mul ae91da553484 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsTrm.lean#L38-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsTrm.lean#L38-L57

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
variable {K : Type*} [CommRing K] {N : ℕ}

theorem P2M_Formalism_MainNotions_BridgeLemma__rows_upUni_mul_ae91da553484 {L M : Matrix (Fin N) (Fin N) K} (hL : IsUpUni L) (hM : IsUpUni M) : IsUpUni (L * M) := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«rows_upUni_mul» := P2M_Formalism_MainNotions_BridgeLemma__rows_upUni_mul_ae91da553484
