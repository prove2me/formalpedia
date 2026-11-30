-- Prove2me | Theorems.hex_75.hex_cf.Thm_P2M_Formalism_MainNotions_BridgeLemma__exists_not_mem_mul_mem_span_42c8eb4cf6bb
-- name    : P2M_Formalism_MainNotions_BridgeLemma__exists_not_mem_mul_mem_span_42c8eb4cf6bb
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:00:05.560924+00:00
-- url     : https://prove2.me/theorems/75cfba7a-f38e-5131-b3e2-119e6ada373c
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  exists not mem mul mem span 42c8eb4cf6bb: P2 M Formalism Main Notions Bridge Lemma  exists not mem mul mem span 42c8eb4cf6bb
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  exists not mem mul mem span 42c8eb4cf6bb construction uses the P2 M Formalism Main Notions Bridge Lemma  exists not mem mul mem span 42c8eb4cf6bb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/LatDetSqOfCyclicDualQuotient.lean#L15-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/LatDetSqOfCyclicDualQuotient.lean#L15-L29

import Definitions.hex_5f.hex_2b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_ForPrimeFlagLattice
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_d0.hex_fe.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_LatDetSqOfCyclicDualQuotient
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
open NumberField Module IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.MainNotions.BridgeLemma
open Formalism.MainNotions.LatticeGluingRadicals
variable {E : Type} [Field E] [NumberField E]

theorem P2M_Formalism_MainNotions_BridgeLemma__exists_not_mem_mul_mem_span_42c8eb4cf6bb {P : Ideal (𝓞 E)} (hP : P.IsMaximal) {t : 𝓞 E} (ht : t ∈ P) (ht2 : t ∉ P ^ 2) :
    ∃ c : 𝓞 E, c ∉ P ∧ ∀ x ∈ P, c * x ∈ Ideal.span {t} := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«exists_not_mem_mul_mem_span» := P2M_Formalism_MainNotions_BridgeLemma__exists_not_mem_mul_mem_span_42c8eb4cf6bb
