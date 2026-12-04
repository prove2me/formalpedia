-- Prove2me | Theorems.hex_d4.hex_c1.Thm_GlobalTheory_UPel_Sm_Model_not_infUniv_const
-- name    : GlobalTheory.UPel.Sm.Model.not_infUniv_const
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T22:47:39.119953+00:00
-- url     : https://prove2.me/theorems/d4c14d4c-0925-5a77-a0a0-5b5b6a2f239a
-- title:
--   Model: not inf Univ const
-- statement:
--   The Model construction uses the not inf Univ const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/KottwitzDimSignatureOneOne.lean#L38-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/KottwitzDimSignatureOneOne.lean#L38-L66

import Mathlib
import Definitions.hex_b6.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_InfUniv
import Definitions.hex_f2.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsObjMap
import Definitions.hex_da.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ObjMapCompAlt
import Definitions.hex_b1.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LbIsoPullCompOfEq
import Definitions.hex_bd.hex_1c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KottwitzDimSignatureOneOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.Sm GlobalTheory.UPel.Sm.Model
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel
variable {F : Type} [Field F] [NumberField F] [IsCMField F] {D : Datum F} {p N : ℕ}

theorem GlobalTheory.UPel.Sm.Model.not_infUniv_const {k : Type} [Field k] {b : Sp k ⟶ Sp (D.OEp p)} (o : Obj D p N b)
    (u : Obj D p N (spMap (algebraMap k (DualNumber k)) ≫ b))
    (m : ObjMap u o (spMap (algebraMap k (DualNumber k)))) : ¬ InfUniv u := by sorry
