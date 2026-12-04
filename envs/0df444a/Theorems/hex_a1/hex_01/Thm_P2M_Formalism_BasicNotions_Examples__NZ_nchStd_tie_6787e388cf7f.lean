-- Prove2me | Theorems.hex_a1.hex_01.Thm_P2M_Formalism_BasicNotions_Examples__NZ_nchStd_tie_6787e388cf7f
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_nchStd_tie_6787e388cf7f
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T08:01:52.266365+00:00
-- url     : https://prove2.me/theorems/a101b387-2770-5dcb-a2ff-90d1058ddb89
-- title:
--   P2 M Formalism Basic Notions Examples  NZ nch Std tie 6787e388cf7f: P2 M Formalism Basic Notions Examples  NZ nch Std tie 6787e388cf7f
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ nch Std tie 6787e388cf7f construction uses the P2 M Formalism Basic Notions Examples  NZ nch Std tie 6787e388cf7f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/EACentral.lean#L114-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/EACentral.lean#L114-L115

import Definitions.hex_a9.hex_4b.Def_Formalism_LocalRingCardinality_SpanPowerMembership_EmbeddingBaseFieldMul
import Definitions.hex_5b.hex_a4.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowD
import Definitions.hex_e5.hex_47.Def_Formalism_LocalRingCardinality_SpanPowerMembership_EACentral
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
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.Inhab
open scoped TensorProduct
variable (D : D7) [hL : IsEmpty D.nd.Loc] (C : TwCore D.R D.host D.what₂ D.LL0 D.nd) (Ed : NzE C) (n : ℕ → ℕ)
  (he : ∀ g : G0g D.nd, D.what₂.embLL ((Ed.eL g : ↥D.LL0) : D.what₂.LL) = D.ntypes.e0.coeff g)
variable (Z : StdRows D n)
variable (hLL0 : ∀ x : D.what₂.LL, x ∈ D.LL0)

theorem P2M_Formalism_BasicNotions_Examples__NZ_nchStd_tie_6787e388cf7f : NChTie (recN D C (Ed.toIn n) he) (nchStd D C Ed n he Z hLL0) := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«nchStd_tie» := P2M_Formalism_BasicNotions_Examples__NZ_nchStd_tie_6787e388cf7f
