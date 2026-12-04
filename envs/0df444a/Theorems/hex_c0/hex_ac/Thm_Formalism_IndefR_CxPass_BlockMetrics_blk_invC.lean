-- Prove2me | Theorems.hex_c0.hex_ac.Thm_Formalism_IndefR_CxPass_BlockMetrics_blk_invC
-- name    : Formalism.IndefR.CxPass.BlockMetrics.blk_invC
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T11:41:21.94615+00:00
-- url     : https://prove2.me/theorems/c0ac17bc-26db-5c4e-982f-29688cc5b74a
-- title:
--   Block Metrics: blk inv C
-- statement:
--   The Block Metrics construction uses the blk inv C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/CxPassMet.lean#L566-L587
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/CxPassMet.lean#L566-L587

import Mathlib
import Definitions.hex_15.hex_fc.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPassSk
import Definitions.hex_72.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RowLatLemmas
import Definitions.hex_6b.hex_19.Def_Formalism_LocalToGlobal_Divisibility_FramesLemmas
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_50.hex_4e.Def_Formalism_BranchSandwichDivisors_StatementL
import Definitions.hex_ae.hex_e3.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPassMet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.CxPass Formalism.IndefR.CxPass.BlockMetrics
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV
variable {K : Type} [Field K] [NumberField K] [StarRing K]

theorem Formalism.IndefR.CxPass.BlockMetrics.blk_invC (hu : QuotUnitary) (σ : K →+* ℂ) {a ng dg : ℕ} (H : Matrix (Fin a) (Fin a) K)
    (vg : Matrix (Fin a) (Fin ng) K) (A : Matrix (Fin a) (Fin a) K) (Hg : Matrix (Fin ng) (Fin ng) K)
    (Pg : Matrix (Fin dg) (Fin ng) K) (R R' : Matrix (Fin ng) (Fin ng) K) (ρ : Matrix (Fin dg) (Fin dg) K)
    (hHg : Hg = vgᴴ * H * vg) (hvg : ∀ i j, vg i j ∈ cmMax K)
    (hA : ∀ i j, A i j ∈ cmMax K) (hpos : (Hg.map σ).PosDef) (hPg : Function.Surjective (Pg.map σ).mulVec)
    (hvR : vg * R = A * vg) (hRR : R * R' = 1) (hAu : Aᴴ * H * A = H) (hN : Pg * R = ρ * Pg) :
    (ρ.map σ)ᴴ * quotMetC (Pg.map σ) (Hg.map σ) * ρ.map σ = quotMetC (Pg.map σ) (Hg.map σ) := by sorry
