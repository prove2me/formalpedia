-- Prove2me | Theorems.hex_97.hex_9b.Thm_GlobalTheory_FinalJoin_FieldAlg_fnAlgClosed_of_pins
-- name    : GlobalTheory.FinalJoin.FieldAlg.fnAlgClosed_of_pins
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T13:07:54.418065+00:00
-- url     : https://prove2.me/theorems/979ba1dd-6cba-5efe-9ee9-543deb5c366f
-- title:
--   Field Alg: fn Alg Closed of pins
-- statement:
--   The Field Alg construction uses the fn Alg Closed of pins property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/FunctionFieldAlgClosedLevel.lean#L25-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/FunctionFieldAlgClosedLevel.lean#L25-L38

import Mathlib
import Definitions.hex_52.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_XiValIffXiAt
import Definitions.hex_b0.hex_4c.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepthTie
import Definitions.hex_bd.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Jets_EmbShortThLeThetaPlain
import Definitions.hex_94.hex_55.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsLatticeEmbeddingLiftDatumHermitianSpace
import Definitions.hex_07.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsDatumRankOne
import Definitions.hex_b5.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CoeffFieldAlgClosedFunctionFieldOfTorsionDefinedStatement
import Definitions.hex_08.hex_af.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CmCurveTorsionDefinedOverOfWeberValuesStatement
import Definitions.hex_3e.hex_80.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_FunctionFieldAlgClosedLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj GlobalTheory.FinalJoin GlobalTheory.CompRat
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FinalJoin GlobalTheory.FinalJoin.FieldAlg

theorem GlobalTheory.FinalJoin.FieldAlg.fnAlgClosed_of_pins : ∀ (D : D7) (Q : Par D), Q.Pins → Q.Canon → ∀ n : ℕ, 0 < n → CurveOver (hostOfRecord D) (FO D) n → ∀ j, InR D j → ∀ (l₂ : Level Q.H) (Xo₂ : Moduli (Q.Dw j) l₂) (c₂ : Coeff l₂), l₂.A = 1 → l₂.M ∣ n → c₂.F = Q.c.F → FnAlgClosed Xo₂ c₂ := by sorry
