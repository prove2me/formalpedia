-- Prove2me | Theorems.hex_69.hex_08.Thm_P2M_Formalism_MainNotions_RamifiedCoefficientChains_S9_GM_qp_mem_A__8297fe807bad
-- name    : P2M_Formalism_MainNotions_RamifiedCoefficientChains_S9_GM_qp_mem_A__8297fe807bad
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T11:27:00.911553+00:00
-- url     : https://prove2.me/theorems/6908f0ba-0085-549e-a834-3b12fc3fe9bd
-- title:
--   P2 M Formalism Main Notions Ramified Coefficient Chains S9 GM qp mem A  8297fe807bad: P2 M Formalism Main Notions Ramified Coefficient Chains S9 GM qp mem A  8297fe807bad
-- statement:
--   The P2 M Formalism Main Notions Ramified Coefficient Chains S9 GM qp mem A  8297fe807bad construction uses the P2 M Formalism Main Notions Ramified Coefficient Chains S9 GM qp mem A  8297fe807bad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DlOfQp.lean#L57-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DlOfQp.lean#L57-L58

import Definitions.hex_29.hex_f8.Def_Formalism_SharpRestriction_LevelLetterCocycles_JumpsInLetterOfEvenIndex
import Definitions.hex_65.hex_b2.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvOZeroHigh
import Definitions.hex_4c.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_RkMultVNonneg
import Definitions.hex_ea.hex_90.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_ExistsXPowMul
import Definitions.hex_66.hex_4c.Def_Formalism_SharpRestriction_LevelLetterCocycles_EvaluationAtUniformizerPower
import Definitions.hex_da.hex_8c.Def_Formalism_SharpRestriction_LevelLetterCocycles_DlOfQp
import Theorems.hex_9e.hex_49.Thm_P2M_Formalism_MainNotions_N_Pv_LocalLengthBound_qp_mem_A__a7db08d03ea4
import Theorems.hex_02.hex_81.Thm_P2M_Formalism_MainNotions_RamifiedCoefficientChains_Sh_DT_qp_mem_A__3292c98ca442

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.S9 Formalism.MainNotions.RamifiedCoefficientChains.S9.GM
open Module Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.S9 Formalism.MainNotions.RamifiedCoefficientChains.S9.LD Formalism.MainNotions.RamifiedCoefficientChains.S9.DetD
  Formalism.MainNotions.RamifiedCoefficientChains.S9.ShB Formalism.MainNotions.RamifiedCoefficientChains.S9.DetS TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ} [NeZero n]
    (W : LocWach PD LL O v n)

theorem P2M_Formalism_MainNotions_RamifiedCoefficientChains_S9_GM_qp_mem_A__8297fe807bad : Formalism.MainNotions.LiftingTheory.qp W ∈ W.AΔ := by sorry

alias «Formalism».«MainNotions».«RamifiedCoefficientChains».«S9».«GM».«qp_mem_AΔ» := P2M_Formalism_MainNotions_RamifiedCoefficientChains_S9_GM_qp_mem_A__8297fe807bad
