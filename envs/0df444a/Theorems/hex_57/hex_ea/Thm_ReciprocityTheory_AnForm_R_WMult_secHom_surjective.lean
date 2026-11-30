-- Prove2me | Theorems.hex_57.hex_ea.Thm_ReciprocityTheory_AnForm_R_WMult_secHom_surjective
-- name    : ReciprocityTheory.AnForm.R.WMult.secHom_surjective
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T05:28:02.481318+00:00
-- url     : https://prove2.me/theorems/57ea6b46-b950-5fa9-bbdb-f3943f971122
-- title:
--   WMult: sec Hom surjective
-- statement:
--   The WMult construction uses the sec Hom surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/RegularLocalRings/WMultB.lean#L9-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/RegularLocalRings/WMultB.lean#L9-L19

import Definitions.hex_c3.hex_cc.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_WMultA
import Definitions.hex_bf.hex_3d.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_WMultB
import Theorems.hex_5c.hex_bf.Thm_ReciprocityTheory_AnForm_R_IrreducibleComponentPreimages_secHom_surjective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.R ReciprocityTheory.AnForm.R.WMult
open AlgebraicGeometry CategoryTheory MvPolynomial
variable {W : Scheme.{0}} {s : W ⟶ Spec (.of ℂ)}

theorem ReciprocityTheory.AnForm.R.WMult.secHom_surjective (P : AffPres s) : Function.Surjective P.secHom := by sorry
