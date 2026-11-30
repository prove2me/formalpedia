-- Prove2me | Theorems.hex_bd.hex_87.Thm_P2M_Formalism_BasicNotions_Examples__NZ_Dl0_int_c34d3ed77463
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_Dl0_int_c34d3ed77463
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T03:55:13.374612+00:00
-- url     : https://prove2.me/theorems/bd8783df-b586-5c25-872e-6b1b3b81e04f
-- title:
--   P2 M Formalism Basic Notions Examples  NZ Dl0 int c34d3ed77463: P2 M Formalism Basic Notions Examples  NZ Dl0 int c34d3ed77463
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ Dl0 int c34d3ed77463 construction uses the P2 M Formalism Basic Notions Examples  NZ Dl0 int c34d3ed77463 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZLevF.lean#L67-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZLevF.lean#L67-L80

import Definitions.hex_18.hex_5b.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevE
import Definitions.hex_ac.hex_11.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevA
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_ae.hex_ff.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ClsLat
import Definitions.hex_69.hex_e5.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_OperatorsPreserveLattices
import Definitions.hex_d4.hex_8b.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevF
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
open Formalism.GradedWeylDivisibility Formalism.MainNotions.G Formalism.L2.G.Model
variable {p : ℕ} {O Kf : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  [CharZero Kf] (P : Places p O Kf)

theorem P2M_Formalism_BasicNotions_Examples__NZ_Dl0_int_c34d3ed77463 (v : Fin P.nV) (s : Fin (P.n' v)) (f : MvPolynomial (Fin (P.m + 1) × Fin (P.m + 1)) Kf)
    (hf : f ∈ Dl0 O P.m (lamAt (P.lam0 v) s) (extO O (P.ι v) (P.σ v) s.val (L0 P v))) :
    ∃ g : MvPolynomial (Fin (P.m + 1) × Fin (P.m + 1)) O, MvPolynomial.map (algebraMap O Kf) g = f := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«Dl0_int» := P2M_Formalism_BasicNotions_Examples__NZ_Dl0_int_c34d3ed77463
