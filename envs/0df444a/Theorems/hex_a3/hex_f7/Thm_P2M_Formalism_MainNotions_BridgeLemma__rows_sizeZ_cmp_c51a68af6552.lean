-- Prove2me | Theorems.hex_a3.hex_f7.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_sizeZ_cmp_c51a68af6552
-- name    : P2M_Formalism_MainNotions_BridgeLemma__rows_sizeZ_cmp_c51a68af6552
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:01:10.320791+00:00
-- url     : https://prove2.me/theorems/a3f7b2e1-b975-5c69-8367-bd1df778d7ed
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  rows size Z cmp c51a68af6552: P2 M Formalism Main Notions Bridge Lemma  rows size Z cmp c51a68af6552
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  rows size Z cmp c51a68af6552 construction uses the P2 M Formalism Main Notions Bridge Lemma  rows size Z cmp c51a68af6552 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsTrm.lean#L255-L282
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsTrm.lean#L255-L282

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

theorem P2M_Formalism_MainNotions_BridgeLemma__rows_sizeZ_cmp_c51a68af6552 (hrd : 0 < D.host.rdE) {b : ℝ} (hb : 1 ≤ b) (c Ch : ℝ) (Z : GramM D) :
    sizeZ D b c Z ≤ b ^ (max (Ch - c) 0 * (D.R.m : ℝ) ^ 2 * D.R.f * ((D.R.rS : ℝ) + 1)) * sizeZ D b Ch Z := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«rows_sizeZ_cmp» := P2M_Formalism_MainNotions_BridgeLemma__rows_sizeZ_cmp_c51a68af6552
