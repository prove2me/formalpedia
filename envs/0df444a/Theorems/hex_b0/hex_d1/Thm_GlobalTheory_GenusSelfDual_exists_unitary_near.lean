-- Prove2me | Theorems.hex_b0.hex_d1.Thm_GlobalTheory_GenusSelfDual_exists_unitary_near
-- name    : GlobalTheory.GenusSelfDual.exists_unitary_near
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T17:06:04.419122+00:00
-- url     : https://prove2.me/theorems/b0d13871-62ae-5eb0-9d87-4ea78d177962
-- title:
--   Genus Self Dual: exists unitary near
-- statement:
--   The Genus Self Dual construction uses the exists unitary near property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/FiniteNotIsUnitOneAddSmul.lean#L306-L336
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/FiniteNotIsUnitOneAddSmul.lean#L306-L336

import Mathlib
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_AdmissibleHarmonicLattice
import Definitions.hex_ca.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsPowLeHalfPart
import Definitions.hex_aa.hex_df.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FiniteResidueFieldAdicCompletionIntegers
import Definitions.hex_f4.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsForallAbvSubLt
import Definitions.hex_65.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FiniteNotIsUnitOneAddSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GenusSelfDual
open NumberField IsDedekindDomain Polynomial
open scoped Matrix
open ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.SelfDualGenus IsLocalRing
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
variable (v : HeightOneSpectrum (𝓞 (maximalRealSubfield E)))

theorem GlobalTheory.GenusSelfDual.exists_unitary_near {p : ℕ} (hp : p ≠ 0)
    (h : ∀ v : HeightOneSpectrum (𝓞 (maximalRealSubfield E)), Matrix (Fin n) (Fin n) (LocAlg v))
    (hh : ∀ v, ((h v).map (locConj v))ᵀ * h v = 1) :
    ∃ γ : Matrix (Fin n) (Fin n) E, (γ.map cc)ᵀ * γ = 1 ∧
      ∀ v, (p : 𝓞 (maximalRealSubfield E)) ∈ v.asIdeal →
        ∀ i j, (((h v).map (locConj v))ᵀ * γ.map (locEmb v)) i j ∈ locOrder v := by sorry
