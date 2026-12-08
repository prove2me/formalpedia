-- Prove2me | Theorems.hex_82.hex_31.Thm_Formalism_L2_Col_vn_inv_natCast_re
-- name    : Formalism.L2.Col.vn_inv_natCast_re
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T05:44:36.141125+00:00
-- url     : https://prove2.me/theorems/82312888-c15d-5698-95fd-22cd7ff060b0
-- title:
--   Col: vn inv nat Cast re
-- statement:
--   The Col construction uses the vn inv nat Cast re property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedValNorm.lean#L62-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedValNorm.lean#L62-L63

import Definitions.hex_56.hex_9d.Def_Formalism_LocalToGlobal_Columns_TiedVal
import Definitions.hex_fa.hex_84.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_FkMapInitMinor
import Definitions.hex_97.hex_c1.Def_Formalism_LocalToGlobal_Columns_TiedValNorm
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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG Formalism.L2.Forms
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {X : Fields} {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 X.E))}
  (lam : X.Tau → DomWeight n) (L : DecoSet X.E n ST SG → Submodule (𝓞 X.E) (Sp X.E n)) (Λ : LevFam X.E X.K n SG)

theorem Formalism.L2.Col.vn_inv_natCast_re (m : ℕ) : (((m : ℕ) : ℂ)⁻¹).re = ((m : ℕ) : ℝ)⁻¹ := by sorry
