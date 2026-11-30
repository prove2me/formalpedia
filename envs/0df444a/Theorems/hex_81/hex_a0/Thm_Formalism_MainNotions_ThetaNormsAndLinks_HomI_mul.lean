-- Prove2me | Theorems.hex_81.hex_a0.Thm_Formalism_MainNotions_ThetaNormsAndLinks_HomI_mul
-- name    : Formalism.MainNotions.ThetaNormsAndLinks.HomI_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:49:36.531941+00:00
-- url     : https://prove2.me/theorems/81a004b9-e9d4-5824-bd07-9853d2f590b8
-- title:
--   Theta Norms And Links: Hom I mul
-- statement:
--   The Theta Norms And Links construction uses the Hom I mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/ThetaNormsAndLinks.lean#L647-L653
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/ThetaNormsAndLinks.lean#L647-L653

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

theorem Formalism.MainNotions.ThetaNormsAndLinks.HomI_mul {f g : W.Forms} (hf : HomI W f) (hg : HomI W g) : HomI W (f * g) := by sorry
