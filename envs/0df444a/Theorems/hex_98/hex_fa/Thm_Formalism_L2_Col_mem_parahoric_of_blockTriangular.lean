-- Prove2me | Theorems.hex_98.hex_fa.Thm_Formalism_L2_Col_mem_parahoric_of_blockTriangular
-- name    : Formalism.L2.Col.mem_parahoric_of_blockTriangular
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T00:22:41.281997+00:00
-- url     : https://prove2.me/theorems/98faa357-e049-5fab-aad4-faa9d7de1318
-- title:
--   Col: mem parahoric of block Triangular
-- statement:
--   The Col construction uses the mem parahoric of block Triangular property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/StdBasisFlagSubmoduleOfBlockTriangular.lean#L344-L368
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/StdBasisFlagSubmoduleOfBlockTriangular.lean#L344-L368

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

theorem Formalism.L2.Col.mem_parahoric_of_blockTriangular (hq : ((q : ℕ) : 𝓞 E) ∈ P.asIdeal) (hu : ((q : ℕ) : 𝓞 E) ∉ P.asIdeal ^ 2) {k₀ rS r t n c : ℕ}
    (hk : k₀ ≤ n) (hr : k₀ + rS < r) (hrN : r ≤ n + c) {κ : Sp E (n + c) ≃ₗ[E] Sp E (n + c)}
    (hκ : κ ∈ stabL E (n + c) (LocE.lamY P q n c fun i => i + 1))
    (hB : (ob2M P q κ).BlockTriangular fun l => betaExponentOfRanks k₀ rS r t (LocE.fPos k₀ c n l.1))
    (hD : ∀ l : Fin (n + c), LocE.fPos k₀ c n l.1 < r → ob2M P q κ l l = 1)
    (hC : ∀ l l' : Fin (n + c), LocE.fPos k₀ c n l.1 < k₀ → LocE.fPos k₀ c n l'.1 = k₀ + rS → ob2M P q κ l l' = 0) :
    κ ∈ LocE.JGsym P q k₀ rS r t n c := by sorry
