-- Prove2me | Theorems.hex_68.hex_f0.Thm_Formalism_L2_Col_mhl_exists_unif
-- name    : Formalism.L2.Col.mhl_exists_unif
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-09T00:04:14.482894+00:00
-- url     : https://prove2.me/theorems/68f0de67-093d-5654-8a01-ecc8efaf971f
-- title:
--   Col: mhl exists unif
-- statement:
--   The Col construction uses the mhl exists unif property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/MtHeckeLoc.lean#L164-L197
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/MtHeckeLoc.lean#L164-L197

import Mathlib
import Definitions.hex_3b.hex_18.Def_Formalism_LocalToGlobal_Columns_TiedUpDnLoc
import Definitions.hex_c8.hex_08.Def_Formalism_LocalToGlobal_Columns_HeckeSpCount
import Definitions.hex_a3.hex_ce.Def_Formalism_LocalToGlobal_Columns_TiedUpDnA
import Definitions.hex_ff.hex_ee.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_LatticeBasisExistsHolds
import Definitions.hex_76.hex_6a.Def_Formalism_LocalToGlobal_Columns_MtHeckeKv
import Definitions.hex_32.hex_37.Def_Formalism_LocalToGlobal_Columns_MtHeckeLoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.UG Formalism.UG.P
open Formalism.L2.DIV (Pl kP St redAt redFn resS)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]

theorem Formalism.L2.Col.mhl_exists_unif {Q P : Pl E} (hQP : Q ≠ P) :
    ∃ π : 𝓞 E, π ∈ Q.asIdeal ∧ π ∉ P.asIdeal ∧ π ≠ 0 ∧
      ∃ c : 𝓞 E, c ∉ Q.asIdeal ∧ ∀ p ∈ Q.asIdeal, ∃ t : 𝓞 E, c * p = π * t := by sorry
