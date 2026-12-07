-- Prove2me | Theorems.hex_4c.hex_e4.Thm_GlobalTheory_GoodSS_separable_comp_smul
-- name    : GlobalTheory.GoodSS.separable_comp_smul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:40:34.847689+00:00
-- url     : https://prove2.me/theorems/4ce451c8-e416-53d3-b37d-2442871f9faf
-- title:
--   Good SS: separable comp smul
-- statement:
--   The Good SS construction uses the separable comp smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SeparableCompSmul.lean#L29-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SeparableCompSmul.lean#L29-L41

import Mathlib
import Definitions.hex_01.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_OffRange
import Definitions.hex_bf.hex_f9.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_NHkRow
import Definitions.hex_2e.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodProjectorBaseChangeForms
import Definitions.hex_a7.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BaseChangePolynomialAnnihilatesDescentStatement
import Definitions.hex_39.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HeckeCommutationRealExpansionStatement
import Definitions.hex_56.hex_81.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SeparableCompSmul
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.IntegralHeckeForms Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial GlobalTheory.LiftLeaf GlobalTheory.SupLaw
open Formalism.IndefR.NX
open scoped TensorProduct
open GlobalTheory GlobalTheory.GoodSS

theorem GlobalTheory.GoodSS.separable_comp_smul {K : Type} [Field K] {p : K[X]} (hp : p.Separable) {a : K} (ha : a ≠ 0) :
    (p.comp (Polynomial.C a * Polynomial.X)).Separable := by sorry
