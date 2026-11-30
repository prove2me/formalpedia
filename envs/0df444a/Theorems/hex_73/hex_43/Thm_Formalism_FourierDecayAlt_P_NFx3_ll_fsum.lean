-- Prove2me | Theorems.hex_73.hex_43.Thm_Formalism_FourierDecayAlt_P_NFx3_ll_fsum
-- name    : Formalism.FourierDecayAlt.P.NFx3.ll_fsum
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T11:38:43.927522+00:00
-- url     : https://prove2.me/theorems/73430c4c-4db3-4b97-90e0-8a68bf80a2d4
-- title:
--   NFx3: ll fsum
-- statement:
--   The NFx3 construction uses the ll fsum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/InterpolationInverseMatrixSumIdentity.lean#L236-L246
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/InterpolationInverseMatrixSumIdentity.lean#L236-L246

import Definitions.hex_d1.hex_a7.Def_Formalism_HermitianCurvature_StatementNF
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_f2.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelCoordinatesCommute
import Definitions.hex_d6.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterpolationInverseMatrixSumIdentity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open Matrix Finset Polynomial
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx3
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.NF
variable {k r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {i : Fin (r + 1)} {D : Set (Mx k r)}

theorem Formalism.FourierDecayAlt.P.NFx3.ll_fsum {T : (Mx k r → E) → Mx k r → E} (hT : Qx2.LL k r i D T) {ι : Type*} (s : Finset ι) (a : ι → ℂ)
    (f : ι → Mx k r → E) (hf : ∀ σ, SmoothLev k r i D (f σ)) {g : Mx k r} (hg : g ∈ Glev k r i ∩ D) :
    T (fun y => ∑ σ ∈ s, a σ • f σ y) g = ∑ σ ∈ s, a σ • T (f σ) g := by sorry
