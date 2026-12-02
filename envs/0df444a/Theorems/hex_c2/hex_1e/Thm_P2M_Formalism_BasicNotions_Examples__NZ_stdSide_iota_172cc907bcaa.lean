-- Prove2me | Theorems.hex_c2.hex_1e.Thm_P2M_Formalism_BasicNotions_Examples__NZ_stdSide_iota_172cc907bcaa
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_stdSide_iota_172cc907bcaa
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T23:21:45.168949+00:00
-- url     : https://prove2.me/theorems/c21e7fee-2459-5f81-ac13-2d7eeba40d74
-- title:
--   P2 M Formalism Basic Notions Examples  NZ std Side iota 172cc907bcaa: P2 M Formalism Basic Notions Examples  NZ std Side iota 172cc907bcaa
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ std Side iota 172cc907bcaa construction uses the P2 M Formalism Basic Notions Examples  NZ std Side iota 172cc907bcaa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZRowB.lean#L97-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZRowB.lean#L97-L99

import Definitions.hex_d3.hex_68.Def_Formalism_LocalRingCardinality_DataAmbForm
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_80.hex_09.Def_Formalism_LocalRingCardinality_DataDIVDefs
import Definitions.hex_10.hex_1a.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowA
import Definitions.hex_ea.hex_97.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowB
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
open NumberField IsDedekindDomain Formalism.BasicNotions
variable (D : D7) (c : CentralCharacterOne D) {EE : Type} [NormedAddCommGroup EE] [InnerProductSpace ℂ EE]
  [FiniteDimensional ℂ EE] {n : ℕ} (b : OrthonormalBasis (Fin n) ℂ EE)

theorem P2M_Formalism_BasicNotions_Examples__NZ_stdSide_iota_172cc907bcaa (μ) : (stdSide D c b).iota μ = LinearMap.id := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«stdSide_iota» := P2M_Formalism_BasicNotions_Examples__NZ_stdSide_iota_172cc907bcaa
