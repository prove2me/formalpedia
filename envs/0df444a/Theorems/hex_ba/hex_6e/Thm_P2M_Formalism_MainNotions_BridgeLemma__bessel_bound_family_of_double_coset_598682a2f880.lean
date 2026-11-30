-- Prove2me | Theorems.hex_ba.hex_6e.Thm_P2M_Formalism_MainNotions_BridgeLemma__bessel_bound_family_of_double_coset_598682a2f880
-- name    : P2M_Formalism_MainNotions_BridgeLemma__bessel_bound_family_of_double_coset_598682a2f880
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:26:18.324902+00:00
-- url     : https://prove2.me/theorems/ba6e0dc1-9e28-4ade-887f-c7efdfb74a0e
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  bessel bound family of double coset 598682a2f880: P2 M Formalism Main Notions Bridge Lemma  bessel bound family of double coset 598682a2f880
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  bessel bound family of double coset 598682a2f880 construction uses the P2 M Formalism Main Notions Bridge Lemma  bessel bound family of double coset 598682a2f880 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BesselBoundFamilyOfDoubleCoset.lean#L80-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BesselBoundFamilyOfDoubleCoset.lean#L80-L82

import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
import Definitions.hex_82.hex_7d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselBoundFamilyOfDoubleCoset
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped InnerProductSpace
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₄
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.OnePlaceEstimates
variable {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps)

theorem P2M_Formalism_MainNotions_BridgeLemma__bessel_bound_family_of_double_coset_598682a2f880 (Ch Cg0 Cq : ℝ) (hDD : ∀ Cg ≥ Cg0, FamilyDoubleCosetBesselBound Fm Ch Cg Cq) (hE : ∀ Cg ≥ Cg0, ExtSmF Fm Ch Cg Cq) :
    ∀ Cg ≥ Cg0, ∀ x (i : Fm.Ix x), adm22 (Fm.D x i) Ch Cg Cq := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₄».«bessel_bound_family_of_double_coset» := P2M_Formalism_MainNotions_BridgeLemma__bessel_bound_family_of_double_coset_598682a2f880
