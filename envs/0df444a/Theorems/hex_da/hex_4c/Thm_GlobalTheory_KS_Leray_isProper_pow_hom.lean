-- Prove2me | Theorems.hex_da.hex_4c.Thm_GlobalTheory_KS_Leray_isProper_pow_hom
-- name    : GlobalTheory.KS.Leray.isProper_pow_hom
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T06:01:03.290718+00:00
-- url     : https://prove2.me/theorems/da4c17fc-9617-59cf-8bb5-33a3a3f19711
-- title:
--   Leray: is Proper pow hom
-- statement:
--   The Leray construction uses the is Proper pow hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChartBundleQuotientEquivalence.lean#L12-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChartBundleQuotientEquivalence.lean#L12-L14

import Mathlib
import Definitions.hex_c7.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HxiTZeroComb
import Definitions.hex_73.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_Uniformised
import Definitions.hex_2f.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatBCKsProj
import Definitions.hex_00.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsProperEighthFibrePowerOver
import Definitions.hex_8a.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartBundleQuotientEquivalence
import Theorems.hex_93.hex_91.Thm_GlobalTheory_Cartier_IsRegularFn_pow
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.EtC GlobalTheory.UPel.HT GlobalTheory.PELU GlobalTheory.KS
open scoped TensorProduct Matrix
open GlobalTheory GlobalTheory.KS GlobalTheory.KS.Leray

theorem GlobalTheory.KS.Leray.isProper_pow_hom {S : Scheme.{0}} (A : Over S) (hA : IsProper A.hom) (m : ℕ) :
    IsProper (GlobalTheory.KS.pow A m).hom := by sorry
