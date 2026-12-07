-- Prove2me | Theorems.hex_7e.hex_86.Thm_GlobalTheory_T_adapted_plane_orthogonal_idempotents
-- name    : GlobalTheory.T.adapted_plane_orthogonal_idempotents
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T09:36:40.305697+00:00
-- url     : https://prove2.me/theorems/7e86818d-2a7b-5f0b-9630-7ef5f827fb49
-- title:
--   T: adapted plane orthogonal idempotents
-- statement:
--   The T construction uses the adapted plane orthogonal idempotents property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPlaneOrthogonalIdempotentsStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPlaneOrthogonalIdempotentsStatement.lean#L12-L13

import Mathlib
import Definitions.hex_36.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneOrthogonalIdempotents
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_20.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_Idem3
import Definitions.hex_2a.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneOrthogonalIdempotentsStatement
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.UnipHaar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.adapted_plane_orthogonal_idempotents : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (n n₁ : ℕ) (W : Spc F E n) (W₁ : Spc F E n₁) (H : Plane E n n₁) (i₀ i₁ : ℕ), (∀ x, σ (σ x) = x) → (∀ i j, σ (W.J j i) = -W.J i j) → W.J.det ≠ 0 → H.IsAdapted σ B W W₁ i₀ i₁ → CompleteOrthogonalIdempotents (idem3 σ W.J H) ∧ (∀ a, idem3 σ W.J H a ∈ ((inclR (F := F) (E := E) (AF F)).mapMatrix (m := Fin n)).range) ∧ ∀ a, ∃ a', GlobalTheory.UnipHaar.adj σ W.J (idem3 σ W.J H a) = idem3 σ W.J H a' ∧ wt3 a' = -wt3 a := by sorry
