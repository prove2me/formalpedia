-- Prove2me | Theorems.hex_b0.hex_8f.Thm_GlobalTheory_GaussMean_OneVec_dens_of_herm
-- name    : GlobalTheory.GaussMean.OneVec.dens_of_herm
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T23:47:03.158129+00:00
-- url     : https://prove2.me/theorems/b08f4227-7ccb-5019-8610-8fa3afd887a3
-- title:
--   One Vec: dens of herm
-- statement:
--   The One Vec construction uses the dens of herm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/OneVectorCcOfSiegelWeil.lean#L327-L339
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/OneVectorCcOfSiegelWeil.lean#L327-L339

import Mathlib
import Definitions.hex_e1.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SiegelMeanCc
import Definitions.hex_fc.hex_42.Def_Formalism_UnipotentAdelicQuotients_SiegelWeilUnitaryConvergent
import Definitions.hex_0c.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OneVectorCcOfSiegelWeil
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.GaussMean GlobalTheory.GaussMean.OneVec
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {R : Type} [CommRing R] [Algebra F R] [TopologicalSpace R] [IsTopologicalRing R] [MeasurableSpace R]
  [BorelSpace R]

theorem GlobalTheory.GaussMean.OneVec.dens_of_herm (h : IsCMExt F E σ) {M : ℕ} {J : Matrix (Fin M) (Fin M) E} (hJ : IsHermND σ J)
    {μ : Measure (Fin 1 → Fin M → R ⊗[F] E)} {ν : Measure R} {B : Set R} (hB : ∀ s ∈ B, IsUnit s)
    {Φ : (Fin 1 → Fin M → R ⊗[F] E) → ℂ} {g : HermR R σ 1 → ℂ}
    (hd : IsContDensityOn μ (gramR R σ J) Subtype.val (ν.map (hermOne R h))
      {S | IsUnit (S : Matrix (Fin 1) (Fin 1) (R ⊗[F] E)).det} Φ g) :
    IsContDensityOn μ (fun X => qR R σ J (X 0)) id ν B Φ (fun s => g (hermOne R h s)) := by sorry
