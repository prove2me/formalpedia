-- Prove2me | Theorems.hex_b1.hex_22.Thm_P2M_Formalism_MainNotions_BridgeLemma__rowsT_chSh_conj_e7974e040308
-- name    : P2M_Formalism_MainNotions_BridgeLemma__rowsT_chSh_conj_e7974e040308
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:00:56.123604+00:00
-- url     : https://prove2.me/theorems/b122c091-a7a1-5346-8ade-c19279d9886e
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  rows T ch Sh conj e7974e040308: P2 M Formalism Main Notions Bridge Lemma  rows T ch Sh conj e7974e040308
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  rows T ch Sh conj e7974e040308 construction uses the P2 M Formalism Main Notions Bridge Lemma  rows T ch Sh conj e7974e040308 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsTrm.lean#L816-L818
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsTrm.lean#L816-L818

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
open NumberField
variable {D : D7}

theorem P2M_Formalism_MainNotions_BridgeLemma__rowsT_chSh_conj_e7974e040308 (T T' : ℕ) (F : LFlag (hS D) D.R.rS (T : D.host.E)) (F' : LFlag (hS D) D.R.rS (T' : D.host.E))
    (φ : D.host.E →+* ℂ) : chSh T T' F F' (ComplexEmbedding.conjugate φ) = chSh T T' F F' φ := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«rowsT_chSh_conj» := P2M_Formalism_MainNotions_BridgeLemma__rowsT_chSh_conj_e7974e040308
