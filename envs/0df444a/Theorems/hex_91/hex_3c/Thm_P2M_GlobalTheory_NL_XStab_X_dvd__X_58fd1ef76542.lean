-- Prove2me | Theorems.hex_91.hex_3c.Thm_P2M_GlobalTheory_NL_XStab_X_dvd__X_58fd1ef76542
-- name    : P2M_GlobalTheory_NL_XStab_X_dvd__X_58fd1ef76542
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T23:21:23.702839+00:00
-- url     : https://prove2.me/theorems/913c4f79-09a1-4e1e-8489-7579920eaf3b
-- title:
--   P2 M Global Theory NL XStab X dvd  X 58fd1ef76542: P2 M Global Theory NL XStab X dvd  X 58fd1ef76542
-- statement:
--   The P2 M Global Theory NL XStab X dvd  X 58fd1ef76542 construction uses the P2 M Global Theory NL XStab X dvd  X 58fd1ef76542 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/Xstab.lean#L34-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/Xstab.lean#L34-L41

import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_2c.hex_52.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_Xstab
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.XStab
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n)

theorem P2M_GlobalTheory_NL_XStab_X_dvd__X_58fd1ef76542 (g : W.Gam) : W.X ∣ W.γA g W.X := by sorry

alias «GlobalTheory».«NL».«XStab».«X_dvd_γX» := P2M_GlobalTheory_NL_XStab_X_dvd__X_58fd1ef76542
