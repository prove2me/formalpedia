-- Prove2me | Theorems.hex_ca.hex_c5.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_locCone_mk_027744b712cb
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_locCone_mk_027744b712cb
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-25T08:44:04.019187+00:00
-- url     : https://prove2.me/theorems/cac5e4af-f616-4798-a352-f38c0ce4cfef
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman loc Cone mk 027744b712cb: P2 M Ground Theory Heights  Heights Kleiman loc Cone mk 027744b712cb
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman loc Cone mk 027744b712cb construction uses the P2 M Ground Theory Heights  Heights Kleiman loc Cone mk 027744b712cb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PTildeTailLoc.lean#L42-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PTildeTailLoc.lean#L42-L55

import Mathlib
import Definitions.hex_6b.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PTildeTailCone
import Definitions.hex_c6.hex_ca.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PTildeTailLoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial
noncomputable section
universe u w
variable {S : Type u} [CommRing S] {Ω : Type w} [Field Ω] [Algebra S Ω] {N : ℕ}
  {x : Fin (N + 1) → Ω}
variable (M : FinGradedSub (S := S) (x := x) Ω)

theorem P2M_GroundTheory_Heights__Heights_Kleiman_locCone_mk_027744b712cb (I : Finset (Fin (N + 1))) (hI : I ⊆ support x) (m : M.coneSub)
    (s : monos (S := S) I) :
    coneLaurent S x s * locCone M I hI (LocalizedModule.mk m s) = m := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«locCone_mk» := P2M_GroundTheory_Heights__Heights_Kleiman_locCone_mk_027744b712cb
