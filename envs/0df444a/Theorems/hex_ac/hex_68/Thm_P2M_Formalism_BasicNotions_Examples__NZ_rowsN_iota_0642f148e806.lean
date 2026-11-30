-- Prove2me | Theorems.hex_ac.hex_68.Thm_P2M_Formalism_BasicNotions_Examples__NZ_rowsN_iota_0642f148e806
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_rowsN_iota_0642f148e806
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:57:21.117662+00:00
-- url     : https://prove2.me/theorems/ac681a63-973a-56a4-a00e-dddcf54e2ed9
-- title:
--   P2 M Formalism Basic Notions Examples  NZ rows N iota 0642f148e806: P2 M Formalism Basic Notions Examples  NZ rows N iota 0642f148e806
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ rows N iota 0642f148e806 construction uses the P2 M Formalism Basic Notions Examples  NZ rows N iota 0642f148e806 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZRowC.lean#L134-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZRowC.lean#L134-L136

import Definitions.hex_6a.hex_f2.Def_Formalism_LocalRingCardinality_DataBu
import Definitions.hex_10.hex_1a.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowA
import Definitions.hex_33.hex_d6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowC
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
variable {R : Ranks} {LL : Type} [Field LL] [NumberField LL] {embLL : LL →+* ℂ} {P : Rows.Places LL}
  {Tau : Type} [Fintype Tau] {hTau : Fintype.card Tau = R.f} {Dst : ℝ}
  {sha : ℕ → ℕ → ℚ} {hsha : ∀ l e, 0 ≤ sha l e} {cg : ℕ} {hcg : 0 < cg}
  {kb : ∀ j, Tau → Fin (R.sigW j).1 → ℤ} {ks : ∀ j, Tau → Fin (R.sigW j).2 → ℤ}
  {tw : P.Pl → Bool} {htw : ∀ w, tw (P.conj w) = tw w}
  {Word : Type} {cI : Word → Type} [∀ u, Fintype (cI u)] {d Dall d0 : ℕ} {hd : d ≤ Dall}
  {FT : Type} [Fintype FT] [DecidableEq FT] {ft : Fin d → FT} {ft0 : Fin d0 → FT}
  {per : ∀ u : Word, Bool → EuclideanSpace ℂ (cI u) → En d → ℂ}
  {eta : ℕ → P.Pl → ℚ} {heta : ∀ j w, 0 ≤ eta j w}
local notation "RN" => (rowsN (R := R) LL embLL P Tau hTau Dst sha hsha cg hcg kb ks tw htw Word cI d Dall d0 hd FT ft ft0
  per eta heta)

theorem P2M_Formalism_BasicNotions_Examples__NZ_rowsN_iota_0642f148e806 (μ : Bool) : (RN).iota μ = (LinearMap.id : En d →ₗ[ℂ] En d) := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«rowsN_iota» := P2M_Formalism_BasicNotions_Examples__NZ_rowsN_iota_0642f148e806
