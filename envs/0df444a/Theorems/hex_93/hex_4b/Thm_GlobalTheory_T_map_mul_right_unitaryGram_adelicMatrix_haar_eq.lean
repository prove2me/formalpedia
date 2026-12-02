-- Prove2me | Theorems.hex_93.hex_4b.Thm_GlobalTheory_T_map_mul_right_unitaryGram_adelicMatrix_haar_eq
-- name    : GlobalTheory.T.map_mul_right_unitaryGram_adelicMatrix_haar_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T02:42:38.446684+00:00
-- url     : https://prove2.me/theorems/934bcd68-8ff6-578c-9b1b-3924e7d09ca9
-- title:
--   T: map mul right unitary Gram adelic Matrix haar eq
-- statement:
--   The T construction uses the map mul right unitary Gram adelic Matrix haar eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MapMulRightUnitaryGramAdelicMatrixHaarEqStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MapMulRightUnitaryGramAdelicMatrixHaarEqStatement.lean#L8-L9

import Mathlib
import Definitions.hex_74.hex_77.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MapMulRightUnitaryGramAdelicMatrixHaarEq
import Definitions.hex_49.hex_cb.Def_Formalism_LocalToGlobal_IndefiniteReal_LocalNewformFunction
import Definitions.hex_d6.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MapMulRightUnitaryGramAdelicMatrixHaarEqStatement
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.map_mul_right_unitaryGram_adelicMatrix_haar_eq : ∀ (D : D7) (N m : ℕ) (K : Matrix (Fin N) (Fin N) D.host.E), (∀ a b, D.sp.cm.sig (K b a) = K a b) → K.det ≠ 0 → ∀ (g : HA (AF D.host.F) D.sp.cm.sig K) (μ : Measure (Mx D m N)), μ.IsAddHaarMeasure → μ.map (fun x : Mx D m N => (HMul.hMul (x : Matrix (Fin m) (Fin N) (AE D)) ((HA.mat (AF D.host.F) D.sp.cm.sig K g).1 : Matrix (Fin N) (Fin N) (AE D)) : Mx D m N)) = μ := by sorry
