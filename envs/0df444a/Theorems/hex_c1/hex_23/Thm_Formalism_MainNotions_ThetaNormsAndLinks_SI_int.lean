-- Prove2me | Theorems.hex_c1.hex_23.Thm_Formalism_MainNotions_ThetaNormsAndLinks_SI_int
-- name    : Formalism.MainNotions.ThetaNormsAndLinks.SI_int
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T20:49:46.348211+00:00
-- url     : https://prove2.me/theorems/c123a465-1355-5f27-a6bf-4a41c80d8fe3
-- title:
--   Theta Norms And Links: SI int
-- statement:
--   The Theta Norms And Links construction uses the SI int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/ThetaNormsAndLinks.lean#L640-L645
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/ThetaNormsAndLinks.lean#L640-L645

import Mathlib
import Definitions.hex_39.hex_7e.Def_Formalism_SharpRestriction_Divisibility_LiftErrorLocal
import Definitions.hex_26.hex_53.Def_Formalism_SharpRestriction_Divisibility_FamilyThetaDenominatorValues
import Definitions.hex_51.hex_44.Def_Formalism_SharpRestriction_Divisibility_ThetaNormsAndLinks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ThetaNormsAndLinks
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open scoped TensorProduct
attribute [instance] QPack.rA QPack.aT QPack.mT QPack.aM QPack.mM
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} (W : WeightAlgebra.PJ D B P j)

theorem Formalism.MainNotions.ThetaNormsAndLinks.SI_int {f : W.Forms} (hf : f ∈ SI W) : ∀ la (y : W.Pt la), 0 ≤ W.vAt la y f := by sorry
