-- Prove2me | Theorems.hex_58.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__NZ_gOf_spec_4388913bbb95
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_gOf_spec_4388913bbb95
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-30T16:20:03.212817+00:00
-- url     : https://prove2.me/theorems/58ed1623-cc9d-5ccd-937c-3fce804199b4
-- title:
--   P2 M Formalism Basic Notions Examples  NZ g Of spec 4388913bbb95: P2 M Formalism Basic Notions Examples  NZ g Of spec 4388913bbb95
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ g Of spec 4388913bbb95 construction uses the P2 M Formalism Basic Notions Examples  NZ g Of spec 4388913bbb95 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZLevJ.lean#L48-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZLevJ.lean#L48-L49

import Definitions.hex_3c.hex_93.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevI
import Definitions.hex_23.hex_9f.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevJ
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
  [CharZero Kf] (P : Places p O Kf) (hp : (p : Kf) ≠ 0)

theorem P2M_Formalism_BasicNotions_Examples__NZ_gOf_spec_4388913bbb95 (L : P.Tup) (hL : P.IsLatTup L) : (levB P hp).smul (gOf P hp L hL) (standardTuple P) = L := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«gOf_spec» := P2M_Formalism_BasicNotions_Examples__NZ_gOf_spec_4388913bbb95
