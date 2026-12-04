-- Prove2me | Theorems.hex_ba.hex_2a.Thm_P2M_Formalism_BasicNotions_Examples__NZ_projectionSide_mem_iff_ae4adda98c82
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_projectionSide_mem_iff_ae4adda98c82
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T08:56:30.544602+00:00
-- url     : https://prove2.me/theorems/ba2aa47e-1905-5d4d-b11d-aafa1a536c72
-- title:
--   P2 M Formalism Basic Notions Examples  NZ projection Side mem iff ae4adda98c82: P2 M Formalism Basic Notions Examples  NZ projection Side mem iff ae4adda98c82
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ projection Side mem iff ae4adda98c82 construction uses the P2 M Formalism Basic Notions Examples  NZ projection Side mem iff ae4adda98c82 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZRowR.lean#L54-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZRowR.lean#L54-L59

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

theorem P2M_Formalism_BasicNotions_Examples__NZ_projectionSide_mem_iff_ae4adda98c82 (μ) (x : En a) : x ∈ (PS).V0 μ ↔ eP a n1 x = x := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«projectionSide_mem_iff» := P2M_Formalism_BasicNotions_Examples__NZ_projectionSide_mem_iff_ae4adda98c82
