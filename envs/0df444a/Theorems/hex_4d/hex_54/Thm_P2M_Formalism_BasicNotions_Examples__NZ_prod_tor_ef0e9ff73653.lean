-- Prove2me | Theorems.hex_4d.hex_54.Thm_P2M_Formalism_BasicNotions_Examples__NZ_prod_tor_ef0e9ff73653
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_prod_tor_ef0e9ff73653
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T16:11:13.936064+00:00
-- url     : https://prove2.me/theorems/4d5479e6-cb44-4c02-b4a2-2a7eafbeea08
-- title:
--   P2 M Formalism Basic Notions Examples  NZ prod tor ef0e9ff73653: P2 M Formalism Basic Notions Examples  NZ prod tor ef0e9ff73653
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ prod tor ef0e9ff73653 construction uses the P2 M Formalism Basic Notions Examples  NZ prod tor ef0e9ff73653 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZLevE.lean#L48-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZLevE.lean#L48-L60

import Definitions.hex_d6.hex_c3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevD
import Definitions.hex_18.hex_5b.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevE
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
open Formalism.GradedWeylDivisibility Formalism.MainNotions.G
variable {p : ℕ} {O Kf : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  [CharZero Kf] (P : Places p O Kf)

theorem P2M_Formalism_BasicNotions_Examples__NZ_prod_tor_ef0e9ff73653 (v0 : Fin P.nV) (a0 : Fin (P.m + 1))
    (m : (Σ v : Fin P.nV, Fin (P.n' v) × (Fin (P.m + 1) × Fin (P.m + 1))) →₀ ℕ) :
    (m.prod fun x n => (if x.1 = v0 ∧ x.2.2.1 = a0 then (2 : Kf)⁻¹ else 1) ^ n) =
      (2 : Kf)⁻¹ ^ (Finsupp.weight (om P) m (v0, a0)) := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«prod_tor» := P2M_Formalism_BasicNotions_Examples__NZ_prod_tor_ef0e9ff73653
