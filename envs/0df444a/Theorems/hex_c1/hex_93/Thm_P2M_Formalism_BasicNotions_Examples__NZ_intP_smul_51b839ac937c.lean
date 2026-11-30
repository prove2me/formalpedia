-- Prove2me | Theorems.hex_c1.hex_93.Thm_P2M_Formalism_BasicNotions_Examples__NZ_intP_smul_51b839ac937c
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_intP_smul_51b839ac937c
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T16:27:18.514163+00:00
-- url     : https://prove2.me/theorems/c193b623-3bb1-5490-b072-4a18fb15edd3
-- title:
--   P2 M Formalism Basic Notions Examples  NZ int P smul 51b839ac937c: P2 M Formalism Basic Notions Examples  NZ int P smul 51b839ac937c
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ int P smul 51b839ac937c construction uses the P2 M Formalism Basic Notions Examples  NZ int P smul 51b839ac937c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZLevF.lean#L63-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZLevF.lean#L63-L65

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

theorem P2M_Formalism_BasicNotions_Examples__NZ_intP_smul_51b839ac937c (o : O) {f : P.Xsp} (hf : f ∈ intP P) : o • f ∈ intP P := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«intP_smul» := P2M_Formalism_BasicNotions_Examples__NZ_intP_smul_51b839ac937c
