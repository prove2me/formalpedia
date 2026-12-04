-- Prove2me | Theorems.hex_b0.hex_a0.Thm_Formalism_L2_Col_mulVec_mem_scaledLattice
-- name    : Formalism.L2.Col.mulVec_mem_scaledLattice
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T00:42:51.987827+00:00
-- url     : https://prove2.me/theorems/b0a0a1f4-e48e-50fb-bf43-f417d93f5075
-- title:
--   Col: mul Vec mem scaled Lattice
-- statement:
--   The Col construction uses the mul Vec mem scaled Lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BlockTriangularMulVecMemPartialFlag.lean#L76-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BlockTriangularMulVecMemPartialFlag.lean#L76-L88

import Definitions.hex_3b.hex_d1.Def_Formalism_LocalToGlobal_Columns_StdBasisFlagSubmoduleOfBlockTriangular
import Definitions.hex_a4.hex_cc.Def_Formalism_LocalToGlobal_Columns_BlockTriangularMulVecMemPartialFlag
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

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

theorem Formalism.L2.Col.mulVec_mem_scaledLattice (hq0 : (q : E) ≠ 0) {N : ℕ} (A : Matrix (Fin N) (Fin N) E) (e : ℕ → ℤ)
    (he : ∀ l l' : Fin N, IntAt P (A l l' * (q : E) ^ (e l'.1 - e l.1))) {v : Sp E N} (hv : v ∈ LocE.sclLat P q N e) :
    A.mulVec v ∈ LocE.sclLat P q N e := by sorry
