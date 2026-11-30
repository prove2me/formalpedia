-- Prove2me | Theorems.hex_b0.hex_f3.Thm_GlobalTheory_FiniteAdelicUnimod_exists_split_finiteAdele
-- name    : GlobalTheory.FiniteAdelicUnimod.exists_split_finiteAdele
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T23:16:01.974562+00:00
-- url     : https://prove2.me/theorems/b0f38616-d945-50f2-b39c-6852fdedf3d4
-- title:
--   Finite Adelic Unimod: exists split finite Adele
-- statement:
--   The Finite Adelic Unimod construction uses the exists split finite Adele property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/FiniteAdelicUnitaryGroupStabilizersUnimodular.lean#L22-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/FiniteAdelicUnitaryGroupStabilizersUnimodular.lean#L22-L61

import Mathlib
import Definitions.hex_0a.hex_66.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_AdelicUnitaryHaarMeasure
import Definitions.hex_9c.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMulRightInvariantHaarAdelicUnitaryGroupHermiti
import Definitions.hex_50.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ArchimedeanUnitaryGroupStabilisersUnimodular
import Definitions.hex_a2.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FiniteAdelicUnitaryGroupStabilizersUnimodular
import Theorems.hex_05.hex_8c.Thm_GlobalTheory_AdelicPointsUnimod_exists_compact_subring
import Theorems.hex_68.hex_5e.Thm_GlobalTheory_AdelicPointsUnimod_exists_sum_tmul
import Theorems.hex_dd.hex_80.Thm_GlobalTheory_AdelicPointsUnimod_isCompact_congSub
import Theorems.hex_3f.hex_73.Thm_GlobalTheory_AdelicPointsUnimod_isCompact_intAd
import Theorems.hex_92.hex_72.Thm_GlobalTheory_AdelicPointsUnimod_modular_of_mem_compact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain Matrix Topology Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicUnimod
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryHaarMeasure
open Formalism.UG (UJ cT intAd)
open scoped TensorProduct NNReal ENNReal Pointwise RestrictedProduct
noncomputable section
open GlobalTheory GlobalTheory.FiniteAdelicUnimod
open GlobalTheory.AdelicPointsUnimod (exists_sum_tmul exists_compact_subring congSub isCompact_congSub
  modular_of_mem_compact isCompact_intAd)
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.FiniteAdelicUnimod.exists_split_finiteAdele {κ : Type} [Finite κ] (a : κ → Af F) :
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra F R) (p : Af F →ₐ[F] R) (e : Af F),
    IsArtinianRing R ∧ Function.Surjective p ∧ p e = 1 ∧ (∀ x, p x = 0 → e * x = 0) ∧
      ∀ k, (1 - e) * a k ∈ intAd F := by sorry
