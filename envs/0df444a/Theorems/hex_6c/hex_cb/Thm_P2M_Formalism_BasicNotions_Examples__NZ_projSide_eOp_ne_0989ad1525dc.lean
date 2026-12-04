-- Prove2me | Theorems.hex_6c.hex_cb.Thm_P2M_Formalism_BasicNotions_Examples__NZ_projSide_eOp_ne_0989ad1525dc
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_projSide_eOp_ne_0989ad1525dc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T08:57:17.883189+00:00
-- url     : https://prove2.me/theorems/6ccbeec2-936e-5b98-bac8-96b455efed58
-- title:
--   P2 M Formalism Basic Notions Examples  NZ proj Side e Op ne 0989ad1525dc: P2 M Formalism Basic Notions Examples  NZ proj Side e Op ne 0989ad1525dc
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ proj Side e Op ne 0989ad1525dc construction uses the P2 M Formalism Basic Notions Examples  NZ proj Side e Op ne 0989ad1525dc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZRowR.lean#L96-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZRowR.lean#L96-L100

import Definitions.hex_ec.hex_d6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowQ
import Definitions.hex_81.hex_c1.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowR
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
variable (D : D7) (c : CentralCharacterOne D)
  (χ0 : Subalgebra.center ℂ (MonoidAlgebra ℂ (G0g D.nd)) →ₐ[ℂ] ℂ) (h0 : χ0 ⟨D.ntypes.e0, c.cen⟩ = 0)
  (hm : D.R.m ≠ 0) {n : ℕ} {EE : Type} [NormedAddCommGroup EE] [InnerProductSpace ℂ EE]
  [FiniteDimensional ℂ EE] (b : OrthonormalBasis (Fin n) ℂ EE) (a n1 : ℕ) (hn : n ≤ n1) (h1 : n1 ≤ a)
local notation "PS" => (projSide D c χ0 h0 hm b a n1 hn h1)

theorem P2M_Formalism_BasicNotions_Examples__NZ_projSide_eOp_ne_0989ad1525dc (μ) (hlt : n1 < a) : (PS).eOp μ ≠ LinearMap.id := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«projSide_eOp_ne» := P2M_Formalism_BasicNotions_Examples__NZ_projSide_eOp_ne_0989ad1525dc
