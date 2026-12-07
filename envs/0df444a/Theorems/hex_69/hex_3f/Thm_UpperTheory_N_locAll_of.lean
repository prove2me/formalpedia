-- Prove2me | Theorems.hex_69.hex_3f.Thm_UpperTheory_N_locAll_of
-- name    : UpperTheory.N.locAll_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:30:03.136031+00:00
-- url     : https://prove2.me/theorems/693fcda2-fbcc-5718-b7df-1cf8f924e02f
-- title:
--   N: loc All of
-- statement:
--   The N construction uses the loc All of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ResidueCharacters/LocAllOf.lean#L16-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ResidueCharacters/LocAllOf.lean#L16-L28

import Mathlib
import Definitions.hex_03.hex_55.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiesAndInputsOfDualityEuler
import Definitions.hex_63.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FontaineAtAll
import Definitions.hex_e1.hex_98.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineRestrictFiniteExtensionJumpsStatement
import Definitions.hex_3e.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrysOnCondOfEveryDatumStatement
import Definitions.hex_14.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlochKatoLocalAllOfTateDualityEulerCharStatement
import Definitions.hex_7f.hex_59.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TheoremTbOfLocalBlochKatoDualityEulerStatement
import Definitions.hex_a7.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TorsionExponentKillsInvariantsNoJumpZeroStatement
import Definitions.hex_0f.hex_17.Def_Development_AutomorphicArithmetic_ResidueCharacters_LiftKOf
import Definitions.hex_a8.hex_8e.Def_Development_AutomorphicArithmetic_ResidueCharacters_InvariantsKilledOverCyclotomic
import Definitions.hex_82.hex_f0.Def_Development_AutomorphicArithmetic_ResidueCharacters_TbKOf
import Definitions.hex_e0.hex_73.Def_Development_AutomorphicArithmetic_ResidueCharacters_TwistK
import Definitions.hex_eb.hex_b3.Def_Development_AutomorphicArithmetic_ResidueCharacters_LocAllOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations

theorem UpperTheory.N.locAll_of (hbk : GlobalTheory.Published.BlochKatoLocal) (htd : Formalism.GaloisCohomology.LocalTateDualityK)
    (hec : Formalism.GaloisCohomology.LocalEulerCharK) (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW)
    (Cm : CmpOf D.loc D.locA HW F) (l : ℕ) [Fact l.Prime] (h54 : LiftingTheory.LiftTheoremAllCases D HW F 23 32 32)
    (hW : ∀ (K : FinExt l) (s : ℕ) (LL : FinExt l) (h : Good K s LL),
      EmbeddingTypeJumps.WachHypothesisLocal (LocalSituation.sit D.loc HW l (D.locA l) K s LL h) ((F l).E K s LL h).tie) :
    UpperTheory.N.LiftK (D.loc l) ∧ UpperTheory.N.InvariantsKilledOverCyclotomic (D.loc l) ∧ UpperTheory.N.TBK (D.loc l) := by sorry
