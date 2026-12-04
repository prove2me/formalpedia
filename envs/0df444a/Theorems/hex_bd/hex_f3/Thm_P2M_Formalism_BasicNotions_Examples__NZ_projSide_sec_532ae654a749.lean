-- Prove2me | Theorems.hex_bd.hex_f3.Thm_P2M_Formalism_BasicNotions_Examples__NZ_projSide_sec_532ae654a749
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_projSide_sec_532ae654a749
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T08:56:23.794779+00:00
-- url     : https://prove2.me/theorems/bdf34645-1b9c-5f8c-958f-6ff3f48b639c
-- title:
--   P2 M Formalism Basic Notions Examples  NZ proj Side sec 532ae654a749: P2 M Formalism Basic Notions Examples  NZ proj Side sec 532ae654a749
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ proj Side sec 532ae654a749 construction uses the P2 M Formalism Basic Notions Examples  NZ proj Side sec 532ae654a749 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZRowR.lean#L61-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZRowR.lean#L61-L69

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

theorem P2M_Formalism_BasicNotions_Examples__NZ_projSide_sec_532ae654a749 (μ) : (∀ y, (PS).iota μ (secB b a y) = y) ∧ (∀ y, secB b a y ∈ (PS).V0 μ) ∧
    (∀ y, ∀ u ∈ (PS).Usp μ, inner ℂ u (secB b a y) = 0) ∧
    ∀ y z, inner ℂ (secB b a y) (secB b a z) = inner ℂ y z := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«projSide_sec» := P2M_Formalism_BasicNotions_Examples__NZ_projSide_sec_532ae654a749
