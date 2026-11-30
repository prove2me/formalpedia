-- Prove2me | Theorems.hex_98.hex_79.Thm_Formalism_L2_DIV_lc_le_of_le_locP
-- name    : Formalism.L2.DIV.lc_le_of_le_locP
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T05:59:04.724708+00:00
-- url     : https://prove2.me/theorems/9879a7e6-907b-4768-83db-7b4329127b11
-- title:
--   DIV: lc le of le loc P
-- statement:
--   The DIV construction uses the lc le of le loc P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefficientsModP/LatticeBasisExistsHolds.lean#L46-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefficientsModP/LatticeBasisExistsHolds.lean#L46-L58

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
variable {K : Type} [Field K] [NumberField K] {W : Type} [AddCommGroup W] [Module (𝓞 K) W]

theorem Formalism.L2.DIV.lc_le_of_le_locP {A B : Submodule (𝓞 K) W}
    (h : ∀ w : HeightOneSpectrum (𝓞 K), A ≤ Formalism.HermitianLatticesTheory.localization₂ w.asIdeal B) : A ≤ B := by sorry
