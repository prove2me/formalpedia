-- Prove2me | Theorems.hex_75.hex_d7.Thm_P2M_Formalism_BasicNotions_Examples__NZ_baseSubspace_top_of_identity_34d7895f7db7
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_baseSubspace_top_of_identity_34d7895f7db7
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T19:04:56.939524+00:00
-- url     : https://prove2.me/theorems/75d7c02c-8ea6-4d36-ad69-8ce7b3779723
-- title:
--   P2 M Formalism Basic Notions Examples  NZ base Subspace top of identity 34d7895f7db7: P2 M Formalism Basic Notions Examples  NZ base Subspace top of identity 34d7895f7db7
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ base Subspace top of identity 34d7895f7db7 construction uses the P2 M Formalism Basic Notions Examples  NZ base Subspace top of identity 34d7895f7db7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZRowB.lean#L17-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZRowB.lean#L17-L18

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

theorem P2M_Formalism_BasicNotions_Examples__NZ_baseSubspace_top_of_identity_34d7895f7db7 {μ} (he : S.eOp μ = LinearMap.id) : S.V0 μ = ⊤ := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«baseSubspace_top_of_identity» := P2M_Formalism_BasicNotions_Examples__NZ_baseSubspace_top_of_identity_34d7895f7db7
