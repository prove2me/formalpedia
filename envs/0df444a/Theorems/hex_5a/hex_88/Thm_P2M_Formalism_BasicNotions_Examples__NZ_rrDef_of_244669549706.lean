-- Prove2me | Theorems.hex_5a.hex_88.Thm_P2M_Formalism_BasicNotions_Examples__NZ_rrDef_of_244669549706
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_rrDef_of_244669549706
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T20:05:19.117938+00:00
-- url     : https://prove2.me/theorems/5a889091-84cc-44c5-84d4-caa70380097b
-- title:
--   P2 M Formalism Basic Notions Examples  NZ rr Def of 244669549706: P2 M Formalism Basic Notions Examples  NZ rr Def of 244669549706
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ rr Def of 244669549706 construction uses the P2 M Formalism Basic Notions Examples  NZ rr Def of 244669549706 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZRowB.lean#L39-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZRowB.lean#L39-L57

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
variable {D : D7} {EE : Type} [NormedAddCommGroup EE] [InnerProductSpace ℂ EE]
  [FiniteDimensional ℂ EE] (S : RowSide D EE)

theorem P2M_Formalism_BasicNotions_Examples__NZ_rrDef_of_244669549706 (Λ : Submodule (𝓞 D.what₂.LL) S.RR.V)
    (h : ∀ w y, S.jEE y ∈ S.RRset (D.what₂.muAt w) ↔ y ∈ Λ) (hL : S.RR.L = Λ) : S.RRDef := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«rrDef_of» := P2M_Formalism_BasicNotions_Examples__NZ_rrDef_of_244669549706
