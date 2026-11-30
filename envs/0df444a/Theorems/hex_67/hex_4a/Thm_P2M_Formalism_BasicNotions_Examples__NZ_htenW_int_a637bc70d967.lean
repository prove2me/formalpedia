-- Prove2me | Theorems.hex_67.hex_4a.Thm_P2M_Formalism_BasicNotions_Examples__NZ_htenW_int_a637bc70d967
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_htenW_int_a637bc70d967
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:55:56.236799+00:00
-- url     : https://prove2.me/theorems/674a87d6-cb50-54e2-8468-e1e2e6ae33b3
-- title:
--   P2 M Formalism Basic Notions Examples  NZ hten W int a637bc70d967: P2 M Formalism Basic Notions Examples  NZ hten W int a637bc70d967
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ hten W int a637bc70d967 construction uses the P2 M Formalism Basic Notions Examples  NZ hten W int a637bc70d967 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZLevF.lean#L82-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZLevF.lean#L82-L99

import Definitions.hex_18.hex_5b.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevE
import Definitions.hex_ac.hex_11.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevA
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_ae.hex_ff.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ClsLat
import Definitions.hex_69.hex_e5.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_OperatorsPreserveLattices
import Definitions.hex_d4.hex_8b.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevF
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

theorem P2M_Formalism_BasicNotions_Examples__NZ_htenW_int_a637bc70d967 (v : Fin P.nV) (y : MvPolynomial (Fin (P.n' v) × (Fin (P.m + 1) × Fin (P.m + 1))) Kf)
    (hy : y ∈ HtenW O (P.lam0 v) fun s => extO O (P.ι v) (P.σ v) s.val (L0 P v)) : P.vEmb v y ∈ intP P := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«htenW_int» := P2M_Formalism_BasicNotions_Examples__NZ_htenW_int_a637bc70d967
