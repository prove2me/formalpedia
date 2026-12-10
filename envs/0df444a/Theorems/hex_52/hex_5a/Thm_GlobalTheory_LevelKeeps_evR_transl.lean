-- Prove2me | Theorems.hex_52.hex_5a.Thm_GlobalTheory_LevelKeeps_evR_transl
-- name    : GlobalTheory.LevelKeeps.evR_transl
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T13:13:04.002324+00:00
-- url     : https://prove2.me/theorems/525ac9c3-4ec9-5be0-8ee3-539abf188551
-- title:
--   Level Keeps: ev R transl
-- statement:
--   The Level Keeps construction uses the ev R transl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/KeepsCuspOfIsUnifAt.lean#L31-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/KeepsCuspOfIsUnifAt.lean#L31-L38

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
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_bd.hex_93.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hA
import Theorems.hex_11.hex_a9.Thm_GlobalTheory_Ex_OneGen_ThG_move
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_1e.hex_c5.Thm_GlobalTheory_LevelUnique_move
import Theorems.hex_c5.hex_4e.Thm_GlobalTheory_ZH_TwSec_Fam_move
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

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

theorem GlobalTheory.LevelKeeps.evR_transl (hpq : 1 ≤ Dw.p + Dw.q) (hA : l.A.Coprime l.M) (γ : LevelAut Dw l) {e : Ix Dw → ℤ} {f : Rul Xo c}
    (hf : f ∈ secZ Xo c e) {S : Type} [CommRing S] [Algebra c.F S] [IsLocalRing S] (y : FrPt Xo c S) :
    evR Xo c (transl Xo c γ f) y = evR Xo c f (move Xo c γ y) := by sorry
