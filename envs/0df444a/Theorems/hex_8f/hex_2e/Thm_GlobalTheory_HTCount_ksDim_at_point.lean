-- Prove2me | Theorems.hex_8f.hex_2e.Thm_GlobalTheory_HTCount_ksDim_at_point
-- name    : GlobalTheory.HTCount.ksDim_at_point
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T05:27:06.069117+00:00
-- url     : https://prove2.me/theorems/8f2efca7-9eab-5593-a1cb-21e64e577ccc
-- title:
--   HTCount: ks Dim at point
-- statement:
--   The HTCount construction uses the ks Dim at point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarrisTaylorKodairaSpencerDirectionsDim.lean#L27-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarrisTaylorKodairaSpencerDirectionsDim.lean#L27-L86

import Mathlib
import Definitions.hex_56.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrysActApply
import Definitions.hex_69.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KodairaSpencerSkewDimSemisimpleTwoRootsStatement
import Definitions.hex_bc.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorRhoPartDeformationDimStatement
import Definitions.hex_c2.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorPairingSkewHodgeLagrangianStatement
import Definitions.hex_2f.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorPolarisationPairingNondegenerateStatement
import Definitions.hex_31.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorCrystalActionAdjointStatement
import Definitions.hex_0d.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorKodairaSpencerDirectionsDim
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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
open GlobalTheory GlobalTheory.HTCount

theorem GlobalTheory.HTCount.ksDim_at_point : ∀ (p : ℕ) [Fact p.Prime] (D : GlobalTheory.UPel.HT.Datum p) (R : Type) [CommRing R] (b : GlobalTheory.UPel.HT.Base D R) (N : ℕ), 3 ≤ N → N.Coprime p → ∀ (k : Type) [Field k] [IsAlgClosed k] (t : Sp k ⟶ Sp R) (o₀ : GlobalTheory.UPel.HT.Obj b N t) (β : R →+* k), t = spMap β → ∀ φ : LinearMap.BilinForm k (HdR o₀.A), GlobalTheory.AbDual.IsCorrForm (dp0 k) (𝟙 _) o₀.A o₀.A o₀.P φ → KSDim (GlobalTheory.HTCount.crysAct o₀) φ (Fil o₀.A) (GlobalTheory.HTCount.lieZ o₀ β) (D.a * (D.n - 1)) := by sorry
