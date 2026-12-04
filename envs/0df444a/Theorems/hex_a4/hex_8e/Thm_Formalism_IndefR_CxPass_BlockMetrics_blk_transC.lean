-- Prove2me | Theorems.hex_a4.hex_8e.Thm_Formalism_IndefR_CxPass_BlockMetrics_blk_transC
-- name    : Formalism.IndefR.CxPass.BlockMetrics.blk_transC
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T11:41:32.809249+00:00
-- url     : https://prove2.me/theorems/a48efecf-3fb5-5389-ae43-85d6bde13e4d
-- title:
--   Block Metrics: blk trans C
-- statement:
--   The Block Metrics construction uses the blk trans C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/CxPassMet.lean#L513-L564
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/CxPassMet.lean#L513-L564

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

theorem Formalism.IndefR.CxPass.BlockMetrics.blk_transC (hq : QuotThrough) (σ : K →+* ℂ) {a ng nb dg db : ℕ} (H : Matrix (Fin a) (Fin a) K)
    (vg : Matrix (Fin a) (Fin ng) K) (vb : Matrix (Fin a) (Fin nb) K) (eb : Matrix (Fin a) (Fin a) K)
    (C : Matrix (Fin ng) (Fin nb) K) (D : Matrix (Fin nb) (Fin ng) K) (Hg : Matrix (Fin ng) (Fin ng) K)
    (Hb : Matrix (Fin nb) (Fin nb) K) (Pg : Matrix (Fin dg) (Fin ng) K) (Pb : Matrix (Fin db) (Fin nb) K)
    (N : Matrix (Fin dg) (Fin dg) K) (J : Matrix (Fin dg) (Fin db) K) (k : ℕ) (hk : 0 < k)
    (hHg : Hg = vgᴴ * H * vg) (hHb : Hb = (k : K)⁻¹ • (vbᴴ * H * vb))
    (hvg : ∀ i j, vg i j ∈ cmMax K) (hvb : ∀ i j, vb i j ∈ cmMax K)
    (heb : ∀ i j, eb i j ∈ cmMax K) (hpos : (Hg.map σ).PosDef) (hPg : Function.Surjective (Pg.map σ).mulVec)
    (hPb : Function.Surjective (Pb.map σ).mulVec) (hDC : D * C = 1) (hvC : vg * C = vb)
    (hvE : vg * (C * D) = eb * vg) (hadj : ebᴴ * H = H * eb) (hN : Pg * (C * D) = N * Pg)
    (hJ : Function.Injective J.mulVec) (hPC : Pg * C = J * Pb) :
    quotMetC (Pb.map σ) (Hb.map σ) =
      (((k : ℝ)⁻¹ : ℝ) : ℂ) • ((J.map σ)ᴴ * quotMetC (Pg.map σ) (Hg.map σ) * J.map σ) := by sorry
