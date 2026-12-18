-- Prove2me | Theorems.hex_79.hex_9f.Thm_GlobalTheory_UPel_HT_exists_repFam_qproj
-- name    : GlobalTheory.UPel.HT.exists_repFam_qproj
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T07:08:31.383667+00:00
-- url     : https://prove2.me/theorems/799fe684-d238-5b66-92a1-5db4b9464435
-- title:
--   HT: exists rep Fam qproj
-- statement:
--   The HT construction uses the exists rep Fam qproj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsQuasiProjectiveHarrisTaylorFamily.lean#L13-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsQuasiProjectiveHarrisTaylorFamily.lean#L13-L36

import Definitions.hex_97.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoLeFinrankLa
import Definitions.hex_b0.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelKernelBoundedRepresentableOfCoprimeStatement
import Definitions.hex_65.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorAuxiliarySymplecticLevelRepresentablStatement
import Definitions.hex_4c.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRepresentingFamilyOfAuxiliaryRepresentatioStatement
import Definitions.hex_84.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsQuasiProjectiveHarrisTaylorFamily
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.SiegelTor

theorem GlobalTheory.UPel.HT.exists_repFam_qproj : ∀ (p : ℕ) [Fact p.Prime] (D : GlobalTheory.UPel.HT.Datum p) (R : Type) [CommRing R]
    [IsNoetherianRing R] (b : Base D R) (N : ℕ), 3 ≤ N → N.Coprime p → ∃ F : RepFam b N, IsQProjOver F.s := by sorry
