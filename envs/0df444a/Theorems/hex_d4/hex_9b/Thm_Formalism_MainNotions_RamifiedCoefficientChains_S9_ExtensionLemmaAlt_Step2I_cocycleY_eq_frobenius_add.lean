-- Prove2me | Theorems.hex_d4.hex_9b.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_ExtensionLemmaAlt_Step2I_cocycleY_eq_frobenius_add
-- name    : Formalism.MainNotions.RamifiedCoefficientChains.S9.ExtensionLemmaAlt.Step2I.cocycleY_eq_frobenius_add
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T10:30:54.965468+00:00
-- url     : https://prove2.me/theorems/d49b3709-96f1-54a0-96b6-9202c5c6de74
-- title:
--   Step2 I: cocycle Y eq frobenius add
-- statement:
--   The Step2 I construction uses the cocycle Y eq frobenius add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/GammaSubCocycleComponent.lean#L85-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/GammaSubCocycleComponent.lean#L85-L89

import Definitions.hex_42.hex_9a.Def_Formalism_SharpRestriction_LevelLetterCocycles_InvariantLetterIdempotentOfFixed
import Definitions.hex_ab.hex_fd.Def_Formalism_SharpRestriction_LevelLetterCocycles_GammaSubCocycleComponent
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
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.S9 Formalism.MainNotions.RamifiedCoefficientChains.S9.ExtensionLemmaAlt Formalism.MainNotions.RamifiedCoefficientChains.S9.ExtensionLemmaAlt.Step2I
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open Formalism.MainNotions.RamifiedCoefficientChains.S9.ExtensionLemmaAlt.Step2L
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
variable (W : LocWach PD LL O v n) (T : LocLat G Qp LL O) (s₁ σ : ℕ) (yv zv : W.DD T)
  (ms t : ZMod n → W.DD T)
variable {W T s₁ σ yv zv}

theorem Formalism.MainNotions.RamifiedCoefficientChains.S9.ExtensionLemmaAlt.Step2I.cocycleY_eq_frobenius_add (c : ZMod n) :
    frobeniusSquareDefectOfLiftCorrection W T s₁ σ yv ms t c = W.φD T (frobeniusShiftDefectOfLiftCorrection W T s₁ σ yv ms t c) + t c := by sorry
