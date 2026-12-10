-- Prove2me | Theorems.hex_5f.hex_b5.Thm_GlobalTheory_LevelKeeps_exists_sec_two
-- name    : GlobalTheory.LevelKeeps.exists_sec_two
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T13:09:55.180961+00:00
-- url     : https://prove2.me/theorems/5fb594c6-be73-5052-8084-29ec691544f8
-- title:
--   Level Keeps: exists sec two
-- statement:
--   The Level Keeps construction uses the exists sec two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/KeepsCuspOfIsUnifAt.lean#L42-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/KeepsCuspOfIsUnifAt.lean#L42-L51

import Mathlib
import Definitions.hex_b3.hex_95.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsIsDeepOfField
import Definitions.hex_f3.hex_cf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemLevEigenIffTransl
import Definitions.hex_a9.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLocalRingTrivSqZeroExt
import Definitions.hex_fd.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RightTranslationLiftEqLevelMoveUnitConst
import Definitions.hex_60.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MovedSectionReadingEqMovedFrameReading
import Definitions.hex_95.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HostHalfRootAddConjEqOne
import Definitions.hex_3c.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLevelBlock
import Definitions.hex_e2.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsSecRdUNeZero
import Definitions.hex_01.hex_00.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MulVecMemIdealLatHat
import Definitions.hex_21.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MemCuspFormsOfMultipleRationalIsometryMove
import Definitions.hex_0b.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KeepsCuspOfIsUnifAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LevelKeeps
open NumberField AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
  ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj GlobalTheory.LevelCusp GlobalTheory.DictMove GlobalTheory.AllWt GlobalTheory.LevDesc
open GlobalTheory.Dict (castFr)
open GlobalTheory.IndefiniteRowSideFullHecke.LevelStructureAutomorphisms (LevelAut)
open GlobalTheory.FormTies (levFull)
open scoped Matrix
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Level H} {Xo : Moduli Dw l} {c : Coeff l}
variable {σ : c.F →+* ℂ} {r : ℕ} {U : Unf Xo c σ r}

theorem GlobalTheory.LevelKeeps.exists_sec_two (hσ : GoodEmb c σ) (hU : IsUnf U) (hr : 1 ≤ r) (k : U.Comp) {x : Frame (U.X k).Ψ r}
    (hx : x ∈ (U.X k).dom) : ∃ f ∈ sec Xo c 0 2, rdU U f k x ≠ 0 := by sorry
