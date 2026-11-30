-- Prove2me | Theorems.hex_a8.hex_4b.Thm_P2M_Formalism_MainNotions_BridgeLemma__localLength_cyclic_not_mem_fe160d344216
-- name    : P2M_Formalism_MainNotions_BridgeLemma__localLength_cyclic_not_mem_fe160d344216
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:00:10.729893+00:00
-- url     : https://prove2.me/theorems/a84b84c8-2e9c-5feb-b978-dd9381f57f1a
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  local Length cyclic not mem fe160d344216: P2 M Formalism Main Notions Bridge Lemma  local Length cyclic not mem fe160d344216
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  local Length cyclic not mem fe160d344216 construction uses the P2 M Formalism Main Notions Bridge Lemma  local Length cyclic not mem fe160d344216 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/LatDetSqOfCyclicDualQuotient.lean#L87-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/LatDetSqOfCyclicDualQuotient.lean#L87-L114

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
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E}

theorem P2M_Formalism_MainNotions_BridgeLemma__localLength_cyclic_not_mem_fe160d344216 {A B : Submodule (𝓞 E) S.V} {t : 𝓞 E}
    (e : (A ⧸ B.comap A.subtype) ≃ₗ[𝓞 E] (𝓞 E ⧸ Ideal.span {t})) (P : Ideal (𝓞 E)) [P.IsPrime] (ht : t ∉ P) :
    Formalism.HermitianLatticesTheory.locLen P A B = 0 := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«localLength_cyclic_not_mem» := P2M_Formalism_MainNotions_BridgeLemma__localLength_cyclic_not_mem_fe160d344216
