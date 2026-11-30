-- Prove2me | Theorems.hex_90.hex_b0.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_HHZ_cmp_a7ef8b6202f9
-- name    : P2M_Formalism_MainNotions_BridgeLemma__rows_HHZ_cmp_a7ef8b6202f9
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T09:18:04.807634+00:00
-- url     : https://prove2.me/theorems/90b0baca-5a81-4fbc-8938-65678e0cf8a6
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  rows HHZ cmp a7ef8b6202f9: P2 M Formalism Main Notions Bridge Lemma  rows HHZ cmp a7ef8b6202f9
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  rows HHZ cmp a7ef8b6202f9 construction uses the P2 M Formalism Main Notions Bridge Lemma  rows HHZ cmp a7ef8b6202f9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsTrm.lean#L284-L312
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsTrm.lean#L284-L312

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

theorem P2M_Formalism_MainNotions_BridgeLemma__rows_HHZ_cmp_a7ef8b6202f9 (hrd : 0 < D.host.rdE) {b : ℝ} (hb : 1 ≤ b) (c Ch : ℝ) (Z : GramM D) :
    HHZ D b c Z ≤ b ^ (c ^ 2 * (D.R.m : ℝ) ^ 3 * D.R.f +
      4 * (max (Ch - c) 0 * (D.R.m : ℝ) ^ 2 * D.R.f * ((D.R.rS : ℝ) + 1))) * sizeZ D b Ch Z ^ 4 := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«rows_HHZ_cmp» := P2M_Formalism_MainNotions_BridgeLemma__rows_HHZ_cmp_a7ef8b6202f9
