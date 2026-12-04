-- Prove2me | Theorems.hex_85.hex_25.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_length_factor_elementary_diag
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.length_factor_elementary_diag
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T19:46:33.069543+00:00
-- url     : https://prove2.me/theorems/85255f61-4450-55a7-8ad8-c8e7fe4295ca
-- title:
--   Local Lattice Bases: length factor elementary diag
-- statement:
--   The Local Lattice Bases construction uses the length factor elementary diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/LocalBasisChangeDecompCompatible.lean#L229-L251
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/LocalBasisChangeDecompCompatible.lean#L229-L251

import Definitions.hex_17.hex_e0.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_WeylLengthDiagonalUnitUniformiser
import Definitions.hex_44.hex_4c.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwDecomp
import Definitions.hex_62.hex_6c.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_ValuationDetBasisChange
import Definitions.hex_6e.hex_99.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLcInt
import Definitions.hex_e8.hex_ba.Def_Formalism_SharpRestriction_GlobalSchurBounds_FiniteModelOfAdmissibleTransports
import Definitions.hex_ec.hex_6c.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_LinearIndependentProdRenameOfCard
import Definitions.hex_db.hex_37.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_LocalBasisChangeDecompCompatible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open MvPolynomial
variable (O : Subring ℂ) {r n : ℕ} (hn : n ≤ r) (ν : Fin n → ℕ)
variable {O}

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.length_factor_elementary_diag (hν : Antitone ν) [IsDiscreteValuationRing O] (hL : bwD_Loc O) (ϖ : O) (hϖ : Irreducible ϖ)
    (ε : Oˣ) (a : ℕ) (j : Fin r) (K₁ K₂ : Matrix (Fin r) (Fin r) ℂ) (h₁ : K₁ ∈ bwA_EO O r) (h₂ : K₂ ∈ bwA_EO O r)
    (hK : K₁.det * K₂.det = 1) (c : ℂ) (hc : c ≠ 0) (η : Oˣ) :
    ∃ N : ℕ, Module.length O (((bwA_span O hn ν).map
          (mvPolynomialRowLinearMap O (K₁ * Matrix.diagonal (Function.update 1 j (((ε : O) * ϖ ^ a : O) : ℂ)⁻¹) * K₂))).map (mvPolynomialScalingMap O c) ⧸
        ((bwA_span O hn ν).map (mvPolynomialScalingMap O (c * ((η : O) : ℂ)))).comap
          (((bwA_span O hn ν).map
            (mvPolynomialRowLinearMap O (K₁ * Matrix.diagonal (Function.update 1 j (((ε : O) * ϖ ^ a : O) : ℂ)⁻¹) * K₂))).map
              (mvPolynomialScalingMap O c)).subtype) = N ∧
      r * N = a * Module.finrank ℤ (Formalism.GradedWeylDivisibility.weyl ℤ r n hn ν) * ∑ b, Formalism.GradedWeylDivisibility.rowNu (r := r) ν b := by sorry
