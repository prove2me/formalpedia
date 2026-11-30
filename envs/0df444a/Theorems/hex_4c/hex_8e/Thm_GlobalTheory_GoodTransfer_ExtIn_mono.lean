-- Prove2me | Theorems.hex_4c.hex_8e.Thm_GlobalTheory_GoodTransfer_ExtIn_mono
-- name    : GlobalTheory.GoodTransfer.ExtIn.mono
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:39:51.477136+00:00
-- url     : https://prove2.me/theorems/4c8e3d0c-4b33-59bd-afc8-ceefc31f3361
-- title:
--   Ext In: mono
-- statement:
--   The Ext In construction uses the mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExtIn.lean#L20-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExtIn.lean#L20-L23

import Mathlib
import Definitions.hex_37.hex_8c.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_BddGood
import Definitions.hex_fc.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExtIn
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_a7.hex_c5.Thm_Formalism_MainNotions_WeightAlgebra_DomAt_mono
import Theorems.hex_f9.hex_da.Thm_Formalism_MainNotions_WeightFamilies_PointsLemma_mono
import Theorems.hex_31.hex_bc.Thm_Formalism_MainNotions_WeightFamilies_QBoundFamilyGivenPolynomials_mono

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GoodTransfer
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}

theorem GlobalTheory.GoodTransfer.ExtIn.mono {Y : Model Xo c β} {S S' : Set Y.X} (h : S ⊆ S') {T : CDVR} {io : c.F →+* T.Fr}
    {x : Sp T.Fr ⟶ Xo.X} (hx : ExtIn Y S T io x) : ExtIn Y S' T io x := by sorry
