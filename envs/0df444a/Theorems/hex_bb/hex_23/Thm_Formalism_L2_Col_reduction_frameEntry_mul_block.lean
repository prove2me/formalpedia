-- Prove2me | Theorems.hex_bb.hex_23.Thm_Formalism_L2_Col_reduction_frameEntry_mul_block
-- name    : Formalism.L2.Col.reduction_frameEntry_mul_block
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T00:19:48.707943+00:00
-- url     : https://prove2.me/theorems/bb23b7bb-66db-51f9-9b5a-940136e829ea
-- title:
--   Col: reduction frame Entry mul block
-- statement:
--   The Col construction uses the reduction frame Entry mul block property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/StdBasisFlagSubmoduleOfBlockTriangular.lean#L577-L640
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/StdBasisFlagSubmoduleOfBlockTriangular.lean#L577-L640

import Definitions.hex_89.hex_bf.Def_Formalism_LocalToGlobal_Columns_ChainOneB
import Definitions.hex_af.hex_b8.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_ChainCounts
import Definitions.hex_3b.hex_d1.Def_Formalism_LocalToGlobal_Columns_StdBasisFlagSubmoduleOfBlockTriangular
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}

theorem Formalism.L2.Col.reduction_frameEntry_mul_block (hq : ((q : ℕ) : 𝓞 E) ∈ P.asIdeal) (hu : ((q : ℕ) : 𝓞 E) ∉ P.asIdeal ^ 2) {k₀ rS r t j n c : ℕ}
    (hk : k₀ ≤ n) (hr : k₀ + rS < r) (hrN : r + j * t ≤ n + c) (ht : 0 < t) {κ κ' : Sp E (n + c) ≃ₗ[E] Sp E (n + c)}
    (hκ : κ ∈ LocE.JGsym P q k₀ rS r t n c) (hκ' : κ' ∈ LocE.JGsym P q k₀ rS r t n c) {i : ℕ} (hi : i < j) (s s' : Fin t) :
    redP P (LocE.entB q k₀ c n c n (fun i => i + 1) (fun i => i + 1) (κ * κ').toLinearMap (r + i * t + s.1) (r + i * t + s'.1)) =
      ∑ u : Fin t, redP P (LocE.entB q k₀ c n c n (fun i => i + 1) (fun i => i + 1) κ.toLinearMap (r + i * t + s.1) (r + i * t + u.1)) *
        redP P (LocE.entB q k₀ c n c n (fun i => i + 1) (fun i => i + 1) κ'.toLinearMap (r + i * t + u.1) (r + i * t + s'.1)) := by sorry
