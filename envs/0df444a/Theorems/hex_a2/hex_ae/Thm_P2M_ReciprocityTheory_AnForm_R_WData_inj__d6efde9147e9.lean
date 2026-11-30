-- Prove2me | Theorems.hex_a2.hex_ae.Thm_P2M_ReciprocityTheory_AnForm_R_WData_inj__d6efde9147e9
-- name    : P2M_ReciprocityTheory_AnForm_R_WData_inj__d6efde9147e9
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:39:27.723469+00:00
-- url     : https://prove2.me/theorems/a2ae4b58-3498-5d89-8e1f-466453516ce6
-- title:
--   P2 M Reciprocity Theory An Form R WData inj  d6efde9147e9: P2 M Reciprocity Theory An Form R WData inj  d6efde9147e9
-- statement:
--   The P2 M Reciprocity Theory An Form R WData inj  d6efde9147e9 construction uses the P2 M Reciprocity Theory An Form R WData inj  d6efde9147e9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/RegularLocalRings/Surj.lean#L44-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/RegularLocalRings/Surj.lean#L44-L67

import Definitions.hex_eb.hex_30.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ExistsClosedOfChartIdeal
import Definitions.hex_01.hex_44.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_BijOnClosedPointsOfIsIso
import Definitions.hex_b4.hex_5c.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_Surj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.R
open MvPolynomial AlgebraicGeometry CategoryTheory
noncomputable section
variable {K : Type} [Fintype K] [Nonempty K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {P D : Ideal (MvPolynomial (Σ k, ι k) ℂ)} {hP : IsMultiHomogIdeal P}
open ReciprocityTheory.AnForm.R.WData
variable (w : WData P D hP)

theorem P2M_ReciprocityTheory_AnForm_R_WData_inj__d6efde9147e9 (hD : IsMultiHomogIdeal D) (c c' : w.Idx) (x : w.M) (hx : x ∈ w.src c) (x' : w.M)
    (hx' : x' ∈ w.src c') (hxD : (fun q => eval (w.coord c x) (w.lift c q)) ∉ conePts D)
    (ho : SameOrbit (fun q => eval (w.coord c x) (w.lift c q))
      (fun q => eval (w.coord c' x') (w.lift c' q))) : x = x' := by sorry

alias «ReciprocityTheory».«AnForm».«R».«WData».«inj'» := P2M_ReciprocityTheory_AnForm_R_WData_inj__d6efde9147e9
