-- Prove2me | Theorems.hex_aa.hex_bb.Thm_P2M_Formalism_MainNotions_BridgeLemma__latDet_sq_of_cyclic_dual_quotient_5b264ba480f5
-- name    : P2M_Formalism_MainNotions_BridgeLemma__latDet_sq_of_cyclic_dual_quotient_5b264ba480f5
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:00:17.366356+00:00
-- url     : https://prove2.me/theorems/aabb0df4-bb4f-5fc5-87e7-18b47e606505
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  lat Det sq of cyclic dual quotient 5b264ba480f5: P2 M Formalism Main Notions Bridge Lemma  lat Det sq of cyclic dual quotient 5b264ba480f5
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  lat Det sq of cyclic dual quotient 5b264ba480f5 construction uses the P2 M Formalism Main Notions Bridge Lemma  lat Det sq of cyclic dual quotient 5b264ba480f5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/LatDetSqOfCyclicDualQuotient.lean#L136-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/LatDetSqOfCyclicDualQuotient.lean#L136-L172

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

theorem P2M_Formalism_MainNotions_BridgeLemma__latDet_sq_of_cyclic_dual_quotient_5b264ba480f5 (M : Submodule (𝓞 E) S.V) (hl : Submodule.IsLattice E M)
    (hint : M ≤ Formalism.HermitianLatticesTheory.dual S.hT M) {T : ℕ} (hT : T.Prime) (hs : SplitsCompl E T) (w₁ : S.V)
    (hw : w₁ ∈ Formalism.HermitianLatticesTheory.dual S.hT M) (hgen : ∀ w ∈ Formalism.HermitianLatticesTheory.dual S.hT M, ∃ a : 𝓞 E, w + a • w₁ ∈ M)
    (hker : ∀ a : 𝓞 E, a • w₁ ∈ M ↔ ((T : ℕ) : 𝓞 E) ∣ a) :
    latDetH S.hT M = Real.sqrt ((T : ℝ) ^ finrank ℚ E) := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«latDet_sq_of_cyclic_dual_quotient» := P2M_Formalism_MainNotions_BridgeLemma__latDet_sq_of_cyclic_dual_quotient_5b264ba480f5
