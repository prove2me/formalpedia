-- Prove2me | Theorems.hex_67.hex_1c.Thm_P2M_Formalism_BasicNotions_Examples__NZ_gPos_diag_4032a2ff6310
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_gPos_diag_4032a2ff6310
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:55:55.98829+00:00
-- url     : https://prove2.me/theorems/671cad8e-be4d-507f-a82b-588b9bc9c6b9
-- title:
--   P2 M Formalism Basic Notions Examples  NZ g Pos diag 4032a2ff6310: P2 M Formalism Basic Notions Examples  NZ g Pos diag 4032a2ff6310
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ g Pos diag 4032a2ff6310 construction uses the P2 M Formalism Basic Notions Examples  NZ g Pos diag 4032a2ff6310 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZLevG.lean#L56-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZLevG.lean#L56-L57

import Definitions.hex_d4.hex_8b.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevF
import Definitions.hex_90.hex_0d.Def_Formalism_SharpRestriction_GrowthBounds_TensorLatticeBounds_DataForm
import Definitions.hex_ba.hex_3d.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevG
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

theorem P2M_Formalism_BasicNotions_Examples__NZ_gPos_diag_4032a2ff6310 (v : Fin P.nV) (s : Fin (P.n' v)) (A : Matrix (Fin (P.m + 1)) (Fin (P.m + 1)) (P.Qq v)) (a : Fin (P.m + 1)) :
    P.gPos v s A a a = P.ι v ((P.σ v ^ s.val) (A a a)) := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«gPos_diag» := P2M_Formalism_BasicNotions_Examples__NZ_gPos_diag_4032a2ff6310
