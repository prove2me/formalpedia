-- Prove2me | Theorems.hex_8d.hex_03.Thm_Formalism_MainNotions_N_K_TBa_crys_of_inj
-- name    : Formalism.MainNotions.N.K.TBa.crys_of_inj
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T00:43:20.246841+00:00
-- url     : https://prove2.me/theorems/8d030463-96f4-5b11-afdf-e12a5b66359c
-- title:
--   TBa: crys of inj
-- statement:
--   The TBa construction uses the crys of inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/TensSubsingleton.lean#L273-L297
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/TensSubsingleton.lean#L273-L297

import Definitions.hex_95.hex_eb.Def_Formalism_SharpRestriction_LevelLetterCocycles_DecompositionData
import Definitions.hex_47.hex_00.Def_Formalism_AdmissibleDesigns_TensSubsingleton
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
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K Formalism.MainNotions.N.K.TBa
open Module Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions Formalism.MainNotions.N TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [IsTopologicalRing LL]
    {O : Type} [CommRing O] [Algebra O LL]
variable {ι : Type} {k : ℕ} (Ms : ι → G →* Matrix (Fin k) (Fin k) LL)
  (hF : TruncatedSeriesCountingIdentities.FontaineAt PD LL O)
variable (hMc : ∀ x, Continuous (Ms x)) (hMs : ∀ x, IsCrys PD (matRep (Ms x)))
include hF hMc hMs

theorem Formalism.MainNotions.N.K.TBa.crys_of_inj (A : GRep G Qp LL O) {m : ℕ} (xs : Fin m → ι) (φ : A.V →ₗ[LL] (Fin m → Fin k → LL))
    (hφ : Function.Injective φ) (heq : ∀ g v, φ (A.ρ g v) = fun a => (Ms (xs a) g).mulVec (φ v a)) :
    IsCrys PD A.ρ ∧ ∀ τ a, IsJumpV PD A.ρ τ a → ∃ x, IsJumpV PD (matRep (Ms x)) τ a := by sorry
