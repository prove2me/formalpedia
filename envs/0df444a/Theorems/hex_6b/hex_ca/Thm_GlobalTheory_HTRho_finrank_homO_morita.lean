-- Prove2me | Theorems.hex_6b.hex_ca.Thm_GlobalTheory_HTRho_finrank_homO_morita
-- name    : GlobalTheory.HTRho.finrank_homO_morita
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T10:04:00.670564+00:00
-- url     : https://prove2.me/theorems/6bcaaa52-7905-5918-bfe4-d2b5edb77a43
-- title:
--   HTRho: finrank hom O morita
-- statement:
--   The HTRho construction uses the finrank hom O morita property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankHomHarrisTaylorOrderMorita.lean#L26-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankHomHarrisTaylorOrderMorita.lean#L26-L73

import Mathlib
import Definitions.hex_56.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrysActApply
import Definitions.hex_b1.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QActMSubAlgebraMap
import Definitions.hex_0a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SqMulFinrankMatrixAlgebraHomEqFinrankMulStatement
import Definitions.hex_14.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsActionFactorThroughTensorCharacterStatement
import Definitions.hex_3e.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorTensorOrderAlgEquivMatrixCharPStatement
import Definitions.hex_ce.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorTensorOrderAlgEquivMatrixCharZeroStatement
import Definitions.hex_d0.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanOneTmulEqTopAlt
import Definitions.hex_66.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankHomHarrisTaylorOrderMorita
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.UPel.Sm GlobalTheory.Cris GlobalTheory.DeRham
open scoped TensorProduct
open GlobalTheory GlobalTheory.HTRho

theorem GlobalTheory.HTRho.finrank_homO_morita : ∀ (p : ℕ) [Fact p.Prime] (D : GlobalTheory.UPel.HT.Datum p) (k : Type) [Field k] [IsAlgClosed k], (∀ n : ℕ, n.Coprime p → (n : k) ≠ 0) → ∀ (χ : 𝓞 D.F →+* k) (X Y : Type) [AddCommGroup X] [Module k X] [FiniteDimensional k X] [AddCommGroup Y] [Module k Y] [FiniteDimensional k Y] (σX : D.O →+* Module.End k X) (σY : D.O →+* Module.End k Y), (∀ c, σX (algebraMap (𝓞 D.F) D.O c) = χ c • 1) → (∀ c, σY (algebraMap (𝓞 D.F) D.O c) = χ c • 1) → D.m ^ 2 * Module.finrank k (GlobalTheory.HTRho.homO σX σY) = Module.finrank k X * Module.finrank k Y := by sorry
