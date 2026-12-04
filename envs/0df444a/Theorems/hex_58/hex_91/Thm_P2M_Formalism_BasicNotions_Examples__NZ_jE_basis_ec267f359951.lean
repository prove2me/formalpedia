-- Prove2me | Theorems.hex_58.hex_91.Thm_P2M_Formalism_BasicNotions_Examples__NZ_jE_basis_ec267f359951
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_jE_basis_ec267f359951
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T07:26:31.647488+00:00
-- url     : https://prove2.me/theorems/58918fa7-87f6-5e18-a612-861a21b5bdff
-- title:
--   P2 M Formalism Basic Notions Examples  NZ j E basis ec267f359951: P2 M Formalism Basic Notions Examples  NZ j E basis ec267f359951
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ j E basis ec267f359951 construction uses the P2 M Formalism Basic Notions Examples  NZ j E basis ec267f359951 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZColH.lean#L34-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZColH.lean#L34-L43

import Definitions.hex_5c.hex_c4.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZColC
import Definitions.hex_64.hex_bb.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZColH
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
variable (ι : Type) [Fintype ι] [DecidableEq ι]
variable {ι} {LL : Type} [Field LL] [NumberField LL] [StarRing LL] (σ : LL →+* ℂ)

theorem P2M_Formalism_BasicNotions_Examples__NZ_jE_basis_ec267f359951 : LinearIndependent ℂ (fun i => jE σ ((stdHLat LL ι).b i)) ∧
    Submodule.span ℂ (Set.range (fun i => jE σ ((stdHLat LL ι).b i))) = ⊤ := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«jE_basis» := P2M_Formalism_BasicNotions_Examples__NZ_jE_basis_ec267f359951
