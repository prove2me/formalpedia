-- Prove2me | Theorems.hex_9e.hex_24.Thm_P2M_Formalism_MainNotions_RamifiedCoefficientChains_S9_ShB_hasSubst____367fccdad766
-- name    : P2M_Formalism_MainNotions_RamifiedCoefficientChains_S9_ShB_hasSubst____367fccdad766
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:22:55.874451+00:00
-- url     : https://prove2.me/theorems/9e2486e0-7b32-56f5-82bc-367e24651ee4
-- title:
--   P2 M Formalism Main Notions Ramified Coefficient Chains S9 Sh B has Subst    367fccdad766: P2 M Formalism Main Notions Ramified Coefficient Chains S9 Sh B has Subst    367fccdad766
-- statement:
--   The P2 M Formalism Main Notions Ramified Coefficient Chains S9 Sh B has Subst    367fccdad766 construction uses the P2 M Formalism Main Notions Ramified Coefficient Chains S9 Sh B has Subst    367fccdad766 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DualLemmaOfDeterminant.lean#L22-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DualLemmaOfDeterminant.lean#L22-L23

import Mathlib
import Definitions.hex_e5.hex_c8.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExpRules
import Definitions.hex_cf.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LengthCokerLe
import Definitions.hex_3a.hex_72.Def_Formalism_SharpRestriction_LevelLetterCocycles_LemmaDN0OfAdmits
import Definitions.hex_06.hex_86.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachQuotientCyclicDecomposition
import Definitions.hex_cd.hex_fe.Def_Formalism_SharpRestriction_LevelLetterCocycles_DualLemmaOfDeterminant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.S9 Formalism.MainNotions.RamifiedCoefficientChains.S9.ShB
open Module Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.S9 Formalism.MainNotions.RamifiedCoefficientChains.S9.LD Formalism.MainNotions.RamifiedCoefficientChains.S9.DetD
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ} [NeZero n]
    (W : LocWach PD LL O v n)

theorem P2M_Formalism_MainNotions_RamifiedCoefficientChains_S9_ShB_hasSubst____367fccdad766 (hz : PowerSeries.constantCoeff W.π₀₁ = 0) : PowerSeries.HasSubst W.π₀₁ := by sorry

alias «Formalism».«MainNotions».«RamifiedCoefficientChains».«S9».«ShB».«hasSubst_π₀» := P2M_Formalism_MainNotions_RamifiedCoefficientChains_S9_ShB_hasSubst____367fccdad766
