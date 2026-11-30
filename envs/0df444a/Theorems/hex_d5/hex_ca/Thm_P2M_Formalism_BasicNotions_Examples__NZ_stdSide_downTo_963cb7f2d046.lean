-- Prove2me | Theorems.hex_d5.hex_ca.Thm_P2M_Formalism_BasicNotions_Examples__NZ_stdSide_downTo_963cb7f2d046
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_stdSide_downTo_963cb7f2d046
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T03:39:39.710046+00:00
-- url     : https://prove2.me/theorems/d5cad6b1-4523-41f2-81a2-ac76a9509e93
-- title:
--   P2 M Formalism Basic Notions Examples  NZ std Side down To 963cb7f2d046: P2 M Formalism Basic Notions Examples  NZ std Side down To 963cb7f2d046
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ std Side down To 963cb7f2d046 construction uses the P2 M Formalism Basic Notions Examples  NZ std Side down To 963cb7f2d046 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZRowB.lean#L92-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZRowB.lean#L92-L95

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

theorem P2M_Formalism_BasicNotions_Examples__NZ_stdSide_downTo_963cb7f2d046 (μ) (j : ℕ) : (stdSide D c b).downTo μ j = LinearMap.id := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«stdSide_downTo» := P2M_Formalism_BasicNotions_Examples__NZ_stdSide_downTo_963cb7f2d046
