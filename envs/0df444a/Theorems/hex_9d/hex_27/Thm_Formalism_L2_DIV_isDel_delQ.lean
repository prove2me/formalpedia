-- Prove2me | Theorems.hex_9d.hex_27.Thm_Formalism_L2_DIV_isDel_delQ
-- name    : Formalism.L2.DIV.isDel_delQ
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T09:47:18.824172+00:00
-- url     : https://prove2.me/theorems/9d271503-b64b-5857-9034-2fba4f747751
-- title:
--   DIV: is Del del Q
-- statement:
--   The DIV construction uses the is Del del Q property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/QLocTied.lean#L244-L260
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/QLocTied.lean#L244-L260

import Definitions.hex_6b.hex_1b.Def_Formalism_LocalToGlobal_UnitaryNorms_CharDiv
import Definitions.hex_ab.hex_60.Def_Formalism_LocalToGlobal_UnitaryNorms_DefsDatum
import Definitions.hex_d3.hex_01.Def_Formalism_SharpRestriction_Divisibility_ZetaProductPairs
import Definitions.hex_5b.hex_a4.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowD
import Definitions.hex_f6.hex_19.Def_Formalism_LocalToGlobal_Divisibility_QLocTied
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix NumberField IsDedekindDomain Formalism.BasicNotions Formalism.DoubleCosetMeasures Formalism.L2.Host
open scoped ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.DIV
open QLoc
variable {D : D7} {C : CharFrame D} {nch : NChoice D}

theorem Formalism.L2.DIV.isDel_delQ (Tp : TupTied D C nch) (μ : D.what₂.Tup) {P : HeightOneSpectrum (𝓞 D.host.E)}
    (h : ¬ (Tp.xi μ).UnrAt P) : IsDel P (delQ Tp μ P) := by sorry
