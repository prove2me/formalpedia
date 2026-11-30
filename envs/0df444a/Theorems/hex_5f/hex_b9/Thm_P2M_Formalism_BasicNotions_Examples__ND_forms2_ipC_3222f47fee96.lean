-- Prove2me | Theorems.hex_5f.hex_b9.Thm_P2M_Formalism_BasicNotions_Examples__ND_forms2_ipC_3222f47fee96
-- name    : P2M_Formalism_BasicNotions_Examples__ND_forms2_ipC_3222f47fee96
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:58:00.088837+00:00
-- url     : https://prove2.me/theorems/5fb9b4d1-e396-4910-8da6-96e0b042879d
-- title:
--   P2 M Formalism Basic Notions Examples  ND forms2 ip C 3222f47fee96: P2 M Formalism Basic Notions Examples  ND forms2 ip C 3222f47fee96
-- statement:
--   The P2 M Formalism Basic Notions Examples  ND forms2 ip C 3222f47fee96 construction uses the P2 M Formalism Basic Notions Examples  ND forms2 ip C 3222f47fee96 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/UnitDivisorGood.lean#L204-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/UnitDivisorGood.lean#L204-L206

import Definitions.hex_82.hex_5a.Def_Formalism_LocalRingCardinality_SpanPowerMembership_TrivialLocalDataRank
import Definitions.hex_04.hex_0d.Def_Formalism_CyclotomicNorms_StatementT
import Definitions.hex_0f.hex_51.Def_Formalism_LocalRingCardinality_SpanPowerMembership_UnitDivisorGood
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.ND
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Examples₂
variable (Tau : Type) [Fintype Tau]
variable (Tau : Type) [Fintype Tau] (T : ℕ) [hT : Fact T.Prime]
  {LL : Type} [Field LL] [NumberField LL] [StarRing LL] (embLL : LL →+* ℂ)
  (Pl : Rows.Places LL) (hTau : Fintype.card Tau = R0.f) (Dst : ℝ) (hD : 0 < Dst)

theorem P2M_Formalism_BasicNotions_Examples__ND_forms2_ipC_3222f47fee96 (φ ψ : FU) :
    (forms2 Tau T embLL Pl hTau Dst hD).ipC 0 φ ψ = starRingEnd ℂ (φ () ()) * ψ () () := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«ND».«forms2_ipC» := P2M_Formalism_BasicNotions_Examples__ND_forms2_ipC_3222f47fee96
