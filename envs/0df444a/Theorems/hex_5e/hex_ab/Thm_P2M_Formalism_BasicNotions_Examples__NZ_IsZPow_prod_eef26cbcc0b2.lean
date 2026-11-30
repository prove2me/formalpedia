-- Prove2me | Theorems.hex_5e.hex_ab.Thm_P2M_Formalism_BasicNotions_Examples__NZ_IsZPow_prod_eef26cbcc0b2
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_IsZPow_prod_eef26cbcc0b2
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T16:40:25.052054+00:00
-- url     : https://prove2.me/theorems/5eabebb2-a4f1-54f9-b56e-d763037f4711
-- title:
--   P2 M Formalism Basic Notions Examples  NZ Is ZPow prod eef26cbcc0b2: P2 M Formalism Basic Notions Examples  NZ Is ZPow prod eef26cbcc0b2
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ Is ZPow prod eef26cbcc0b2 construction uses the P2 M Formalism Basic Notions Examples  NZ Is ZPow prod eef26cbcc0b2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZLevG.lean#L38-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZLevG.lean#L38-L45

import Definitions.hex_d4.hex_8b.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevF
import Definitions.hex_90.hex_0d.Def_Formalism_SharpRestriction_GrowthBounds_TensorLatticeBounds_DataForm
import Definitions.hex_ba.hex_3d.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevG
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.NZ
open Formalism.GradedWeylDivisibility Formalism.MainNotions.G Formalism.L2.G.Model Formalism.MainNotions.G.LatticeSystems
variable {p : ℕ} {O Kf : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  [CharZero Kf] (P : Places p O Kf)

theorem P2M_Formalism_BasicNotions_Examples__NZ_IsZPow_prod_eef26cbcc0b2 {b : Kf} (hb : b ≠ 0) {ι : Type*} (s : Finset ι) (f : ι → Kf) (h : ∀ i ∈ s, IsZPow b (f i)) :
    IsZPow b (∏ i ∈ s, f i) := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«IsZPow».«prod» := P2M_Formalism_BasicNotions_Examples__NZ_IsZPow_prod_eef26cbcc0b2
