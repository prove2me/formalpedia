-- Prove2me | Theorems.hex_af.hex_7d.Thm_Formalism_L2_Col_mhl_intAt_mul_int
-- name    : Formalism.L2.Col.mhl_intAt_mul_int
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-09T00:06:18.030484+00:00
-- url     : https://prove2.me/theorems/af7d81c3-a17c-59cb-a9eb-5554b7f58d45
-- title:
--   Col: mhl int At mul int
-- statement:
--   The Col construction uses the mhl int At mul int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/MtHeckeLoc.lean#L211-L216
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/MtHeckeLoc.lean#L211-L216

import Mathlib
import Definitions.hex_3b.hex_18.Def_Formalism_LocalToGlobal_Columns_TiedUpDnLoc
import Definitions.hex_c8.hex_08.Def_Formalism_LocalToGlobal_Columns_HeckeSpCount
import Definitions.hex_a3.hex_ce.Def_Formalism_LocalToGlobal_Columns_TiedUpDnA
import Definitions.hex_ff.hex_ee.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_LatticeBasisExistsHolds
import Definitions.hex_76.hex_6a.Def_Formalism_LocalToGlobal_Columns_MtHeckeKv
import Definitions.hex_32.hex_37.Def_Formalism_LocalToGlobal_Columns_MtHeckeLoc
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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

theorem Formalism.L2.Col.mhl_intAt_mul_int {Q : Pl E} (w : 𝓞 E) {u : E ⊗[F] Formalism.L2.Herm.Af F} (h : IntAtA Q u) :
    IntAtA Q (iA F E (algebraMap (𝓞 E) E w) * u) := by sorry
