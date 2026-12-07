-- Prove2me | Theorems.hex_d9.hex_2e.Thm_GlobalTheory_LeviSplit_lines_ring
-- name    : GlobalTheory.LeviSplit.lines_ring
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:35:52.350268+00:00
-- url     : https://prove2.me/theorems/d92e7a48-cf66-5a7d-84bf-5424829abab1
-- title:
--   Levi Split: lines ring
-- statement:
--   The Levi Split construction uses the lines ring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SkewPlaneModularCharacter.lean#L108-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SkewPlaneModularCharacter.lean#L108-L130

import Mathlib
import Definitions.hex_df.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipParLeUnipFlag
import Definitions.hex_86.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ConstTermOnMulLeftOfNormalizer
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_7c.hex_fc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LanglandsSquareIntegrable_df33a606a46bb65f
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_ca.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlaneOrthogonalGramRestrictionStatement
import Definitions.hex_44.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsConstAlong
import Definitions.hex_a4.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousToGAd
import Definitions.hex_5e.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlaneComplementFirst
import Definitions.hex_d4.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewPlaneModularCharacter
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ComplexConjugate
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.FlagCT GlobalTheory.ThK.FlagPar
noncomputable section
open GlobalTheory GlobalTheory.LeviSplit
open Matrix

theorem GlobalTheory.LeviSplit.lines_ring {R : Type} [CommRing R] {n n₁ : ℕ} (c : R →+* R) {J g : Matrix (Fin n) (Fin n) R}
    {ι : Matrix (Fin n) (Fin n₁) R} {L : Matrix (Fin n₁) (Fin n) R} {x y : Fin n → R} {t s : Rˣ}
    (hxy : x ⬝ᵥ J *ᵥ (c ∘ y) = 1) (hx : (J *ᵥ (c ∘ x)) ᵥ* ι = 0) (hy : (J *ᵥ (c ∘ y)) ᵥ* ι = 0)
    (hD : ι * L + vecMulVec x (J *ᵥ (c ∘ y)) - vecMulVec y (J *ᵥ (c ∘ x)) = 1)
    (hg : gᵀ * J * g.map c = J) (gx : g *ᵥ x = t.1 • x) (gy : g *ᵥ y = s.1 • y) :
    t.1 * c s = 1 ∧ g * ι = ι * (L * g * ι) := by sorry
