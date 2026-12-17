-- Prove2me | Theorems.hex_7f.hex_97.Thm_P2M_GlobalTheory_LvCover_le_coeffF__5bb6b07fbc4a
-- name    : P2M_GlobalTheory_LvCover_le_coeffF__5bb6b07fbc4a
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:22:38.185793+00:00
-- url     : https://prove2.me/theorems/7f97bad8-4b27-5cce-90f3-392889c1494d
-- title:
--   P2 M Global Theory Lv Cover le coeff F  5bb6b07fbc4a: P2 M Global Theory Lv Cover le coeff F  5bb6b07fbc4a
-- statement:
--   The P2 M Global Theory Lv Cover le coeff F  5bb6b07fbc4a construction uses the P2 M Global Theory Lv Cover le coeff F  5bb6b07fbc4a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FiniteDimensionalCoeffF.lean#L76-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FiniteDimensionalCoeffF.lean#L76-L77

import Mathlib
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_be.hex_57.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ModuliSchemeLevelMapsHeckePoints
import Definitions.hex_12.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_NsmulMemSmulTop
import Definitions.hex_13.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LevelMapFiniteEtaleSurjective
import Definitions.hex_77.hex_37.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LevelQuotientRepresentsReduced
import Definitions.hex_b1.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsQProjOverOfIsIso
import Definitions.hex_21.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CardTorsionAbelianVariety
import Definitions.hex_ee.hex_5e.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_RelativeGroupHatForm
import Definitions.hex_78.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalCoeffF
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.LvCover
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}

theorem P2M_GlobalTheory_LvCover_le_coeffF__5bb6b07fbc4a {l₁ l₂ : Level H} (c₁ : Coeff l₁) (c₂ : Coeff l₂) : c₂.F ≤ coeffF c₁ c₂ := by sorry

alias «GlobalTheory».«LvCover».«le_coeffF₂» := P2M_GlobalTheory_LvCover_le_coeffF__5bb6b07fbc4a
