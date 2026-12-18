-- Prove2me | Theorems.hex_af.hex_53.Thm_GlobalTheory_UPoincDown_map_eq_span_pow
-- name    : GlobalTheory.UPoincDown.map_eq_span_pow
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T02:01:55.986243+00:00
-- url     : https://prove2.me/theorems/af53660f-a5f4-553c-8641-8a76163692ff
-- title:
--   UPoinc Down: map eq span pow
-- statement:
--   The UPoinc Down construction uses the map eq span pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdealDescentToComponentCompactification.lean#L28-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdealDescentToComponentCompactification.lean#L28-L43

import Mathlib
import Definitions.hex_91.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UValThruTopOfDisjoint
import Definitions.hex_ab.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationTransferModels
import Definitions.hex_d8.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryNormDescentIdealToComponentStatement
import Definitions.hex_88.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryTraitLiftsToThetaSetupModelStatement
import Definitions.hex_f6.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarisationFunctionMulRamificationIndexStatement
import Definitions.hex_b2.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdealDescentToComponentCompactification
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_06.hex_be.Thm_GlobalTheory_ArcConst_AlgZ_map
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_d0.hex_83.Thm_GlobalTheory_FlagEmb_LeftInv_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_8b.hex_67.Thm_GlobalTheory_KeyRoot_IsValAt_map
import Theorems.hex_c2.hex_f3.Thm_GlobalTheory_KeyRoot_IsVal_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZH GlobalTheory.Poinc
open scoped CategoryTheory.Obj
open GlobalTheory.UPoinc
open GlobalTheory
open Classical
open GlobalTheory GlobalTheory.UPoincDown

theorem GlobalTheory.UPoincDown.map_eq_span_pow {V V' : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [CommRing V'] [IsDomain V']
    [IsDiscreteValuationRing V'] (f : V →+* V') {ϖ : V} (hϖ : Irreducible ϖ) {ϖ' : V'} (hϖ' : Irreducible ϖ') {m : ℕ}
    (hm : Associated (f ϖ) (ϖ' ^ m)) {I : Ideal V} {b : ℕ} (h : I.map f = Ideal.span {ϖ' ^ b}) :
    ∃ a : ℕ, b = m * a ∧ I = Ideal.span {ϖ ^ a} := by sorry
