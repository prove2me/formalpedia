-- Prove2me | Theorems.hex_b6.hex_68.Thm_P2M_Formalism_BasicNotions_Examples__NZ_htupW_le_00c05c6530ec
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_htupW_le_00c05c6530ec
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:55:53.94994+00:00
-- url     : https://prove2.me/theorems/b66804c7-ec4d-5f0d-b566-b640d017205c
-- title:
--   P2 M Formalism Basic Notions Examples  NZ htup W le 00c05c6530ec: P2 M Formalism Basic Notions Examples  NZ htup W le 00c05c6530ec
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ htup W le 00c05c6530ec construction uses the P2 M Formalism Basic Notions Examples  NZ htup W le 00c05c6530ec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZLevC.lean#L68-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZLevC.lean#L68-L91

import Definitions.hex_24.hex_af.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevB
import Definitions.hex_78.hex_ff.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_Cartan
import Definitions.hex_0d.hex_22.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_WeylDim
import Definitions.hex_51.hex_0f.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_SpanTopOf
import Definitions.hex_00.hex_0c.Def_Formalism_SharpRestriction_GrowthBounds_DataG
import Definitions.hex_75.hex_e0.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevC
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

theorem P2M_Formalism_BasicNotions_Examples__NZ_htupW_le_00c05c6530ec (L : P.Tup) (hL : ∀ v (s : Fin (P.n' v)), IsLattice O (extO O (P.ι v) (P.σ v) s.val (L v))) :
    P.HtupW L ≤ (Submodule.span Kf (Set.range (BI P))).restrictScalars O := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«htupW_le» := P2M_Formalism_BasicNotions_Examples__NZ_htupW_le_00c05c6530ec
