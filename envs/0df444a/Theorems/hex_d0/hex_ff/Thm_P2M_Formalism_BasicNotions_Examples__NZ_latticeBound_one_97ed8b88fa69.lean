-- Prove2me | Theorems.hex_d0.hex_ff.Thm_P2M_Formalism_BasicNotions_Examples__NZ_latticeBound_one_97ed8b88fa69
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_latticeBound_one_97ed8b88fa69
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T08:16:52.770928+00:00
-- url     : https://prove2.me/theorems/d0ff8818-15ed-5a4b-8dd6-44b65b3f82ee
-- title:
--   P2 M Formalism Basic Notions Examples  NZ lattice Bound one 97ed8b88fa69: P2 M Formalism Basic Notions Examples  NZ lattice Bound one 97ed8b88fa69
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ lattice Bound one 97ed8b88fa69 construction uses the P2 M Formalism Basic Notions Examples  NZ lattice Bound one 97ed8b88fa69 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZRowG.lean#L44-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZRowG.lean#L44-L51

import Definitions.hex_cc.hex_29.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowF
import Definitions.hex_f2.hex_aa.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowG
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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Examples₂
variable {D : D7} {EE : Type} [NormedAddCommGroup EE] [InnerProductSpace ℂ EE] [FiniteDimensional ℂ EE]
  (S : RowSide D EE)

theorem P2M_Formalism_BasicNotions_Examples__NZ_latticeBound_one_97ed8b88fa69 {n : ℕ} (b : OrthonormalBasis (Fin n) ℂ EE) (ty : Fin n → D.what₂.FT)
    (he : ∀ μ, S.eOp μ = LinearMap.id)
    (hiso : ∀ μ x y, inner ℂ (S.iota μ x) (S.iota μ y) = inner ℂ x y)
    (hs : ∀ μ, Function.Surjective (S.iota μ)) (hl : ∀ μ j π, D.what₂.lamP μ j π = 1) : S.RowLatticeBoundForBasis b ty 1 := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«latticeBound_one» := P2M_Formalism_BasicNotions_Examples__NZ_latticeBound_one_97ed8b88fa69
