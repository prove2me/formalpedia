-- Prove2me | Theorems.hex_91.hex_16.Thm_GlobalTheory_UPel_HT_Gen_HeckeGen_map_zsmul_of_add
-- name    : GlobalTheory.UPel.HT.Gen.HeckeGen.map_zsmul_of_add
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T07:26:52.46793+00:00
-- url     : https://prove2.me/theorems/9116b9ee-d198-5a48-98fa-ed4e60527775
-- title:
--   Hecke Gen: map zsmul of add
-- statement:
--   The Hecke Gen construction uses the map zsmul of add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodsSpanPureDecomposition.lean#L47-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodsSpanPureDecomposition.lean#L47-L49

import Mathlib
import Definitions.hex_19.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsGHeckeMapForget
import Definitions.hex_01.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGenericHeckeMap
import Definitions.hex_58.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHeckeTranslateHarrisTaylorPullbackBase
import Definitions.hex_c0.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenModelEqGenericFibreStatement
import Definitions.hex_61.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHeckeMapFiniteEtaleSurjectiveStatement
import Definitions.hex_59.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorIntegralModelNonemptyStatement
import Definitions.hex_a0.hex_20.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsIsoIffBijectiveOverAlgClosed
import Definitions.hex_ba.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodsSpanPureDecomposition
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Gen
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Gen GlobalTheory.UPel.HT.Gen.HeckeGen
variable {M : Type} [CommGroup M]

theorem GlobalTheory.UPel.HT.Gen.HeckeGen.map_zsmul_of_add {L : Type} [AddCommGroup L] (f : L → M) (hf : ∀ x y, f (x + y) = f x * f y) (j : ℤ)
    (x : L) : f (j • x) = f x ^ j := by sorry
