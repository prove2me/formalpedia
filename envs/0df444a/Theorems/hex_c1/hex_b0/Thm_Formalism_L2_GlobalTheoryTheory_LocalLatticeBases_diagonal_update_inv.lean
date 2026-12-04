-- Prove2me | Theorems.hex_c1.hex_b0.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_diagonal_update_inv
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.diagonal_update_inv
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T19:49:28.006549+00:00
-- url     : https://prove2.me/theorems/c1b0d77b-b9e4-50cc-9bc4-ffef4c42e1e0
-- title:
--   Local Lattice Bases: diagonal update inv
-- statement:
--   The Local Lattice Bases construction uses the diagonal update inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/LocalBasisChangeDecompCompatible.lean#L223-L227
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/LocalBasisChangeDecompCompatible.lean#L223-L227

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

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.diagonal_update_inv (j : Fin r) (p : ℂ) (hp0 : p ≠ 0) :
    Matrix.diagonal (Function.update (1 : Fin r → ℂ) j p⁻¹) * Matrix.diagonal (Function.update 1 j p) = 1 ∧
    Matrix.diagonal (Function.update (1 : Fin r → ℂ) j p) * Matrix.diagonal (Function.update 1 j p⁻¹) = 1 := by sorry
