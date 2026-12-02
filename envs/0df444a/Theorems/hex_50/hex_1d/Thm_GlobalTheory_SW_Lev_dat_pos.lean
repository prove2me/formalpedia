-- Prove2me | Theorems.hex_50.hex_1d.Thm_GlobalTheory_SW_Lev_dat_pos
-- name    : GlobalTheory.SW.Lev.dat_pos
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T16:24:19.335828+00:00
-- url     : https://prove2.me/theorems/501d9815-c9a5-5cf3-a2ab-8751b01dea5c
-- title:
--   Lev: dat pos
-- statement:
--   The Lev construction uses the dat pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/LevelStructureProperties.lean#L590-L595
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/LevelStructureProperties.lean#L590-L595

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_08.hex_80.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ExistsIntMulIntegral
import Definitions.hex_a5.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelStructureProperties
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (omegaStd)
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.Lev
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} {X : Data E r}
variable (D : Level X)
variable {D}
variable {n : ℕ} (hn : r ≤ n)

theorem GlobalTheory.SW.Lev.dat_pos {y : Matrix (Fin n) (Fin r) E} {k : D.J}
    (h : D.Red (fun i => y (Fin.castLE hn i)) k)
    (h' : ∀ k : Fin n, r ≤ (k : ℕ) → Cong X D.𝔪 (y k) 0) : D.dat hn y = (D.lam k : ℂˣ) := by sorry
