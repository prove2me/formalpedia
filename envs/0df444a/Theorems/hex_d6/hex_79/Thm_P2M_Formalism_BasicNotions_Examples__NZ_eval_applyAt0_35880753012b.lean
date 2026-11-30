-- Prove2me | Theorems.hex_d6.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__NZ_eval_applyAt0_35880753012b
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_eval_applyAt0_35880753012b
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T14:57:51.861673+00:00
-- url     : https://prove2.me/theorems/d679add9-4639-53f9-9402-659e95234d25
-- title:
--   P2 M Formalism Basic Notions Examples  NZ eval apply At0 35880753012b: P2 M Formalism Basic Notions Examples  NZ eval apply At0 35880753012b
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ eval apply At0 35880753012b construction uses the P2 M Formalism Basic Notions Examples  NZ eval apply At0 35880753012b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZRowV.lean#L99-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZRowV.lean#L99-L119

import Definitions.hex_b1.hex_d7.Def_Formalism_LocalRingCardinality_DataKerI
import Definitions.hex_56.hex_61.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowV
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.NZ
open Formalism.BasicNotions MvPolynomial
variable {Lt : Type} (N0 N1 : ℕ) (l : ℕ) [Fact l.Prime]

theorem P2M_Formalism_BasicNotions_Examples__NZ_eval_applyAt0_35880753012b (P : MvPolynomial (KM.XZ Lt N0 N1) ℤ) :
    MvPolynomial.eval (xS N0 l) (KM.applyAt0 N0 N1 l (ThE N0 N1 l) P) =
      MvPolynomial.eval₂ (Int.castRingHom ℂ_[l]) (Sum.elim (xS N0 l) (zS N0 N1 l)) P := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«eval_applyAt0» := P2M_Formalism_BasicNotions_Examples__NZ_eval_applyAt0_35880753012b
