-- Prove2me | Theorems.hex_4f.hex_79.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_ExtensionLemmaAlt_lam_nonneg_of_one_lt
-- name    : Formalism.MainNotions.RamifiedCoefficientChains.S9.ExtensionLemmaAlt.lam_nonneg_of_one_lt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T09:36:51.794768+00:00
-- url     : https://prove2.me/theorems/4f79d57e-c50e-5c0c-968c-38d896a723fe
-- title:
--   Extension Lemma Alt: lam nonneg of one lt
-- statement:
--   The Extension Lemma Alt construction uses the lam nonneg of one lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/InvariantLetterIdempotentSmul.lean#L85-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/InvariantLetterIdempotentSmul.lean#L85-L93

import Definitions.hex_24.hex_31.Def_Formalism_SharpRestriction_LevelLetterCocycles_Step1KillXList
import Definitions.hex_b5.hex_cc.Def_Formalism_SharpRestriction_LevelLetterCocycles_PadicValNatFactorialSucc
import Definitions.hex_ef.hex_d3.Def_Formalism_SharpRestriction_LevelLetterCocycles_MultVNonneg
import Definitions.hex_27.hex_7d.Def_Formalism_SharpRestriction_LevelLetterCocycles_InvariantLetterIdempotentSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.S9 Formalism.MainNotions.RamifiedCoefficientChains.S9.ExtensionLemmaAlt
open Module Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.RamifiedCoefficientChains TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
open Polynomial
variable (W : LocWach PD LL O v n) (T : LocLat G Qp LL O)

theorem Formalism.MainNotions.RamifiedCoefficientChains.S9.ExtensionLemmaAlt.lam_nonneg_of_one_lt (l H : ℕ) (hl : 1 < l) : 0 ≤ lam l H := by sorry
