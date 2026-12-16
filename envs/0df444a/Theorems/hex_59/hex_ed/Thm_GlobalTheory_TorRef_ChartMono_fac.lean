-- Prove2me | Theorems.hex_59.hex_ed.Thm_GlobalTheory_TorRef_ChartMono_fac
-- name    : GlobalTheory.TorRef.ChartMono.fac
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T17:32:25.713236+00:00
-- url     : https://prove2.me/theorems/59ed3a4d-1b31-524c-8b6b-6078946bc1a7
-- title:
--   Chart Mono: fac
-- statement:
--   The Chart Mono construction uses the fac property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PolarizedFanTorsionRank.lean#L25-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PolarizedFanTorsionRank.lean#L25-L30

import Mathlib
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_0e.hex_96.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntegralLinearFormOnBasis
import Definitions.hex_b4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LinearFormRealCombination
import Definitions.hex_ed.hex_db.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsPsiCoordOfIsPsiCoord
import Definitions.hex_16.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_PsiCoordExistsUniqueUpToUnitLocal
import Definitions.hex_f0.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizedFanTorsionRank
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef
open GlobalTheory GlobalTheory.TorRef GlobalTheory.TorRef.ChartMono

theorem GlobalTheory.TorRef.ChartMono.fac {G : Type} [CommGroup G] (x₁ x₂ x₃ y : G) (n₁ n₂ n₃ a : ℤ) :
    ((x₁ * y ^ n₁) * (x₂ * y ^ n₂)⁻¹ * (x₃ * y ^ n₃)⁻¹) ^ a = (x₁ * x₂⁻¹ * x₃⁻¹) ^ a * y ^ (a * (n₁ - n₂ - n₃)) := by sorry
