-- Prove2me | Theorems.hex_8e.hex_17.Thm_P2M_Formalism_MainNotions_BridgeLemma__gramProductG0_equiv_invariant_48b8da2a4125
-- name    : P2M_Formalism_MainNotions_BridgeLemma__gramProductG0_equiv_invariant_48b8da2a4125
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T09:16:14.226061+00:00
-- url     : https://prove2.me/theorems/8e17fd65-06fe-4f9c-83bd-f81167f97e4c
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  gram Product G0 equiv invariant 48b8da2a4125: P2 M Formalism Main Notions Bridge Lemma  gram Product G0 equiv invariant 48b8da2a4125
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  gram Product G0 equiv invariant 48b8da2a4125 construction uses the P2 M Formalism Main Notions Bridge Lemma  gram Product G0 equiv invariant 48b8da2a4125 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsTrm.lean#L174-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsTrm.lean#L174-L176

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

theorem P2M_Formalism_MainNotions_BridgeLemma__gramProductG0_equiv_invariant_48b8da2a4125 {Z Z₂ : GramM D} (h : ZEquiv Z Z₂) (u u' : D.what₂.Word) :
    wordPairGramProduct D u u' Z₂ = wordPairGramProduct D u u' Z := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«gramProductG0_equiv_invariant» := P2M_Formalism_MainNotions_BridgeLemma__gramProductG0_equiv_invariant_48b8da2a4125
