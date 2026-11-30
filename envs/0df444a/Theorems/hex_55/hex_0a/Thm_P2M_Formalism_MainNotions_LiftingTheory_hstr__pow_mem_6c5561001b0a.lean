-- Prove2me | Theorems.hex_55.hex_0a.Thm_P2M_Formalism_MainNotions_LiftingTheory_hstr__pow_mem_6c5561001b0a
-- name    : P2M_Formalism_MainNotions_LiftingTheory_hstr__pow_mem_6c5561001b0a
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:28:25.3508+00:00
-- url     : https://prove2.me/theorems/550a6207-02dd-5a6d-bede-225e03bb1670
-- title:
--   P2 M Formalism Main Notions Lifting Theory hstr  pow mem 6c5561001b0a: P2 M Formalism Main Notions Lifting Theory hstr  pow mem 6c5561001b0a
-- statement:
--   The P2 M Formalism Main Notions Lifting Theory hstr  pow mem 6c5561001b0a construction uses the P2 M Formalism Main Notions Lifting Theory hstr  pow mem 6c5561001b0a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/BaseChangePreservesUnitaryOf.lean#L3457-L3464
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/BaseChangePreservesUnitaryOf.lean#L3457-L3464

import Mathlib
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_92.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingBounds
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LiftingTheory
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}

theorem P2M_Formalism_MainNotions_LiftingTheory_hstr__pow_mem_6c5561001b0a (W : LocWach PD LL O v n) (k : ℕ) :
    ∀ a ∈ hstrI O n PD.p, (W.φA ^ k) a ∈ hstrI O n PD.p := by sorry

alias «Formalism».«MainNotions».«LiftingTheory».«hstr_φpow_mem» := P2M_Formalism_MainNotions_LiftingTheory_hstr__pow_mem_6c5561001b0a
