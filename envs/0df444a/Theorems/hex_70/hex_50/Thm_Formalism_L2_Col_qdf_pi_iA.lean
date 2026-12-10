-- Prove2me | Theorems.hex_70.hex_50.Thm_Formalism_L2_Col_qdf_pi_iA
-- name    : Formalism.L2.Col.qdf_pi_iA
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T14:00:53.704786+00:00
-- url     : https://prove2.me/theorems/705033e6-30a4-5d42-ac1f-099afd7cf1c6
-- title:
--   Col: qdf pi i A
-- statement:
--   The Col construction uses the qdf pi i A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TwQLat.lean#L27-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TwQLat.lean#L27-L27

import Definitions.hex_37.hex_2e.Def_Formalism_LocalToGlobal_Columns_TwQTop
import Definitions.hex_c8.hex_c6.Def_Formalism_LocalToGlobal_Columns_MemLocPOfSmul
import Definitions.hex_7d.hex_e0.Def_Formalism_LocalToGlobal_Columns_TwQLat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.DIV (Pl kP underPl St)
open Formalism.UG Formalism.HermitianLatticesTheory
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable {hc : Formalism.BasicNotions.CMData F E} {n : ℕ} [NeZero n] {ST SG Q : Finset (Pl E)} {K : Type} [Field K] {Θ : LevQFam E K n Q}

theorem Formalism.L2.Col.qdf_pi_iA (q : QLoc hc n Q Θ) (P : Q) (e : E) : qPi q P (iA F E e) = q.phi P e := by sorry
