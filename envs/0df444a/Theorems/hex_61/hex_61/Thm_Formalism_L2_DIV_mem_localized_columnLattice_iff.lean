-- Prove2me | Theorems.hex_61.hex_61.Thm_Formalism_L2_DIV_mem_localized_columnLattice_iff
-- name    : Formalism.L2.DIV.mem_localized_columnLattice_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T06:15:23.521681+00:00
-- url     : https://prove2.me/theorems/616124ab-5615-50a2-a2d4-f772b2e145d6
-- title:
--   DIV: mem localized column Lattice iff
-- statement:
--   The DIV construction uses the mem localized column Lattice iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefficientsModP/LatticeBasisExistsHolds.lean#L284-L304
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefficientsModP/LatticeBasisExistsHolds.lean#L284-L304

import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_2f.hex_54.Def_Formalism_LocalToGlobal_Columns_LocWLemmas
import Definitions.hex_4b.hex_36.Def_Lemmata_GeneralBFactSecondBisAlt_Imports
import Definitions.hex_ff.hex_ee.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_LatticeBasisExistsHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField IsDedekindDomain
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions Formalism.L2.Col
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem Formalism.L2.DIV.mem_localized_columnLattice_iff (w : HeightOneSpectrum (𝓞 K)) (B : GL (Fin n) K) (x : Fin n → K) :
    x ∈ Formalism.HermitianLatticesTheory.localization₂ w.asIdeal (colLat B) ↔
      ∀ a, (((B⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ x) a ∈
        Formalism.HermitianLatticesTheory.localization₂ w.asIdeal (1 : Submodule (𝓞 K) K) := by sorry
