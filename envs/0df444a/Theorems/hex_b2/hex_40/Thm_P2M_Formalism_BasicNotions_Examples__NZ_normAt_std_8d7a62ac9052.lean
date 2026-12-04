-- Prove2me | Theorems.hex_b2.hex_40.Thm_P2M_Formalism_BasicNotions_Examples__NZ_normAt_std_8d7a62ac9052
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_normAt_std_8d7a62ac9052
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:01:29.441282+00:00
-- url     : https://prove2.me/theorems/b240c3b2-2337-5444-9bd2-93edc64b5bf1
-- title:
--   P2 M Formalism Basic Notions Examples  NZ norm At std 8d7a62ac9052: P2 M Formalism Basic Notions Examples  NZ norm At std 8d7a62ac9052
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ norm At std 8d7a62ac9052 construction uses the P2 M Formalism Basic Notions Examples  NZ norm At std 8d7a62ac9052 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZColC.lean#L80-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZColC.lean#L80-L83

import Definitions.hex_01.hex_de.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ClassRecordRowDimensionZero
import Definitions.hex_d3.hex_20.Def_Formalism_LocalRingCardinality_SpanPowerMembership_TrivialColumnsRamifiedTop
import Definitions.hex_5c.hex_c4.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZColC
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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.ND
variable (K : Type) [Field K] [NumberField K] [StarRing K] (ι : Type) [Fintype ι] [DecidableEq ι]
variable {K ι} (σ : K →+* ℂ)

theorem P2M_Formalism_BasicNotions_Examples__NZ_normAt_std_8d7a62ac9052 (v : InfinitePlace K) (x : ι → K) :
    Formalism.HermitianLatticesTheory.normAt (stdHLat K ι).b (stdHLat K ι).X v x = Real.sqrt (∑ c, ‖v.embedding (x c)‖ ^ 2) := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«normAt_std» := P2M_Formalism_BasicNotions_Examples__NZ_normAt_std_8d7a62ac9052
