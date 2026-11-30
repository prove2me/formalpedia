-- Prove2me | Theorems.hex_83.hex_93.Thm_P2M_Formalism_MainNotions_BridgeLemma__latDet_of_cyclic_dual_quotient_875394b8d154
-- name    : P2M_Formalism_MainNotions_BridgeLemma__latDet_of_cyclic_dual_quotient_875394b8d154
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:00:17.314537+00:00
-- url     : https://prove2.me/theorems/8393d19e-62e6-5fa9-a551-bd2d4fc72acf
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  lat Det of cyclic dual quotient 875394b8d154: P2 M Formalism Main Notions Bridge Lemma  lat Det of cyclic dual quotient 875394b8d154
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  lat Det of cyclic dual quotient 875394b8d154 construction uses the P2 M Formalism Main Notions Bridge Lemma  lat Det of cyclic dual quotient 875394b8d154 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/LatDetSqOfCyclicDualQuotient.lean#L185-L193
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/LatDetSqOfCyclicDualQuotient.lean#L185-L193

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
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem P2M_Formalism_MainNotions_BridgeLemma__latDet_of_cyclic_dual_quotient_875394b8d154 (D : D7) (M : Submodule (𝓞 D.host.E) (D.sp.X 0).V) (hl : Submodule.IsLattice D.host.E M)
    (hint : M ≤ Formalism.HermitianLatticesTheory.dual (D.sp.X 0).hT M) {T : ℕ} (hT : T.Prime) (hs : SplitsCompl D.host.E T)
    (w₁ : (D.sp.X 0).V) (hw : w₁ ∈ Formalism.HermitianLatticesTheory.dual (D.sp.X 0).hT M)
    (hgen : ∀ w ∈ Formalism.HermitianLatticesTheory.dual (D.sp.X 0).hT M, ∃ a : 𝓞 D.host.E, w + a • w₁ ∈ M)
    (hker : ∀ a : 𝓞 D.host.E, a • w₁ ∈ M ↔ ((T : ℕ) : 𝓞 D.host.E) ∣ a) :
    latDetH (D.sp.X 0).hT M = ((T ^ D.R.f : ℕ) : ℝ) := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«latDet_of_cyclic_dual_quotient» := P2M_Formalism_MainNotions_BridgeLemma__latDet_of_cyclic_dual_quotient_875394b8d154
