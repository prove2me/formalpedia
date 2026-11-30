-- Prove2me | Theorems.hex_8f.hex_a2.Thm_P2M_GlobalTheory_NL_XStab__pow__A_f9efd8fab2c0
-- name    : P2M_GlobalTheory_NL_XStab__pow__A_f9efd8fab2c0
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T04:22:41.665316+00:00
-- url     : https://prove2.me/theorems/8fa28760-7eac-5fd3-a3c8-9d9948d43085
-- title:
--   P2 M Global Theory NL XStab  pow  A f9efd8fab2c0: P2 M Global Theory NL XStab  pow  A f9efd8fab2c0
-- statement:
--   The P2 M Global Theory NL XStab  pow  A f9efd8fab2c0 construction uses the P2 M Global Theory NL XStab  pow  A f9efd8fab2c0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/Xstab.lean#L28-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/Xstab.lean#L28-L32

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

theorem P2M_GlobalTheory_NL_XStab__pow__A_f9efd8fab2c0 (k : ℕ) (g : W.Gam) (a : LetA O n) :
    (W.φA ^ k) (W.γA g a) = W.γA g ((W.φA ^ k) a) := by sorry

alias «GlobalTheory».«NL».«XStab».«φpow_γA» := P2M_GlobalTheory_NL_XStab__pow__A_f9efd8fab2c0
