-- Prove2me | Theorems.hex_5b.hex_97.Thm_Formalism_L2_DIV_lc_mul_notMem
-- name    : Formalism.L2.DIV.lc_mul_notMem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T06:05:07.446051+00:00
-- url     : https://prove2.me/theorems/5b9748cb-e730-44ed-aa4a-1d38c9835efd
-- title:
--   DIV: lc mul not Mem
-- statement:
--   The DIV construction uses the lc mul not Mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefficientsModP/LatticeBasisExistsHolds.lean#L24-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefficientsModP/LatticeBasisExistsHolds.lean#L24-L25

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

theorem Formalism.L2.DIV.lc_mul_notMem (w : HeightOneSpectrum (𝓞 K)) {s t : 𝓞 K} (hs : s ∉ w.asIdeal) (ht : t ∉ w.asIdeal) :
    s * t ∉ w.asIdeal := by sorry
