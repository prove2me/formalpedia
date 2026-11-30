-- Prove2me | Theorems.hex_bd.hex_68.Thm_P2M_Formalism_MainNotions_BridgeLemma__basis_vector_mem_span_c4805ecddb3c
-- name    : P2M_Formalism_MainNotions_BridgeLemma__basis_vector_mem_span_c4805ecddb3c
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T14:59:50.413418+00:00
-- url     : https://prove2.me/theorems/bd68fa63-ffa5-5cfb-b97a-7a950eea6ae1
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  basis vector mem span c4805ecddb3c: P2 M Formalism Main Notions Bridge Lemma  basis vector mem span c4805ecddb3c
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  basis vector mem span c4805ecddb3c construction uses the P2 M Formalism Main Notions Bridge Lemma  basis vector mem span c4805ecddb3c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/DifferentIdealMapNeBot.lean#L33-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/DifferentIdealMapNeBot.lean#L33-L39

import Definitions.hex_36.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_GenericDetOfFlagProductBound
import Definitions.hex_bf.hex_d8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_DifferentIdealMapNeBot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open NumberField Module IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.MainNotions.LatticeGluingRadicals
open scoped nonZeroDivisors
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)

theorem P2M_Formalism_MainNotions_BridgeLemma__basis_vector_mem_span_c4805ecddb3c {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T) (a : Fin D.R.rS) : F0.e a ∈ XS D F0 := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«basis_vector_mem_span» := P2M_Formalism_MainNotions_BridgeLemma__basis_vector_mem_span_c4805ecddb3c
