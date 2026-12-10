-- Prove2me | Theorems.hex_68.hex_22.Thm_Formalism_L2_Col_qdf_over_exists
-- name    : Formalism.L2.Col.qdf_over_exists
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T04:50:24.016488+00:00
-- url     : https://prove2.me/theorems/68224d99-be45-51ff-97a5-f8f8af56dbe2
-- title:
--   Col: qdf over exists
-- statement:
--   The Col construction uses the qdf over exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TwQDCls.lean#L59-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TwQDCls.lean#L59-L75

import Definitions.hex_75.hex_3d.Def_Formalism_LocalToGlobal_Columns_TwQOrb
import Definitions.hex_b1.hex_4f.Def_Formalism_LocalToGlobal_Columns_TwQDCls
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
variable (H : Subgroup (GLG E n SG))

theorem Formalism.L2.Col.qdf_over_exists (q : QLoc hc n Q Θ) (hF : FrLat ST SG q) (hE : FrExists (n := n) ST SG Q) (x : UAd hc n) :
    ∃ p : DecoF E n ST SG Q, FrOver q x.1 p := by sorry
